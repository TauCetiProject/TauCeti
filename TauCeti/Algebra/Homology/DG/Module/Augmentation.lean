/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Tactic.Abel

/-!
# Comparison maps between acyclic augmented complexes

Let `M` and `N` be `R`-modules with differentials `dM` and `dN` and augmentations
`εM : M → R` and `εN : N → R`, such that `εN` vanishes on boundaries, and let `f : M → N` commute
with the differentials and the augmentations. Suppose both augmented complexes are acyclic: a
cycle of augmentation zero is a boundary. Suppose also that `M` has a cycle `s` of augmentation
`1`. Then every relative cycle `(u, w)` of `f`, with `dM u = 0` and `f u = dN w`, is a relative
boundary `(dM u', f u' + dN w')` (`TauCeti.exists_differential_eq_and_add_eq_of_augmentation`).
When `f` is a degree-zero map of differential graded modules this is the acyclicity of the mapping
cone of `f`, written on elements, so it says that `f` is a quasi-isomorphism (compare
`TauCeti.DGRightModuleHom.isQuasiIso_iff_forall_exists`): two resolutions of `R` that are
compatible over `R` are quasi-isomorphic.

The proof is a chase on elements. The cycle `u` has augmentation `εN (dN w) = 0`, so it is a
boundary `dM v`. Then `z = w - f v` is a cycle, and `z - f (εN z • s)` is a cycle of augmentation
zero, hence a boundary `dN w'`, and `u' = v + εN z • s` works.

No grading and no square-zero condition is needed, so the statement is about bare linear maps. It
is the form in which Brown's semi-free resolution of a CW complex is compared with the chains on
its based path space, both being resolutions of the ground ring over the chains on the loop space.

The same element form of quasi-isomorphisms is stable under composition
(`TauCeti.exists_differential_eq_and_comp_add_eq`): if the relative cycles of `g : K → M` and of
`f : M → N` are relative boundaries, so are those of `f ∘ g`. This is how a resolution compared
quasi-isomorphically with the chains on the based path space becomes, through the augmentation of
those chains, a resolution of the ground ring. It also cancels
(`TauCeti.exists_differential_eq_and_add_eq_of_comp`): if the relative cycles of `g` and of
`f ∘ g` are relative boundaries, so are those of `f`. This is the two-out-of-three property of
quasi-isomorphisms that lets a map be compared with a known quasi-isomorphism through a
quasi-isomorphism into its source. It cancels on the right as well
(`TauCeti.exists_differential_eq_and_add_eq_of_comp_right`): if the relative cycles of `f` and of
`f ∘ g` are relative boundaries, so are those of `g`. This is how a map into the chains on a based
path space is a quasi-isomorphism as soon as its augmentation is one, the path space being
contractible.

The element form only depends on the chain homotopy class of a map
(`TauCeti.exists_differential_eq_and_add_eq_of_homotopy`): if `f₁ - f₂ = dN k + k dM` and the
relative cycles of `f₂` are relative boundaries, so are those of `f₁`. A map with a homotopy
inverse has relative cycles that are relative boundaries
(`TauCeti.exists_differential_eq_and_add_eq_of_homotopyInverse`), the element form of the fact
that a homotopy equivalence is a quasi-isomorphism.

## Main results

* `TauCeti.exists_differential_eq_and_add_eq_of_augmentation`: a map compatible with the
  differentials and the augmentations between two acyclic augmented complexes has relative cycles
  that are relative boundaries.
* `TauCeti.exists_differential_eq_and_comp_add_eq`: if the relative cycles of two composable maps
  of complexes are relative boundaries, so are those of their composite.
* `TauCeti.exists_differential_eq_and_add_eq_of_comp`: if the relative cycles of `g` and of
  `f ∘ g` are relative boundaries, so are those of `f`.
* `TauCeti.exists_differential_eq_and_add_eq_of_comp_right`: if the relative cycles of `f` and of
  `f ∘ g` are relative boundaries, so are those of `g`.
* `TauCeti.exists_differential_eq_and_add_eq_of_homotopy`: chain homotopic maps have the same
  property.
* `TauCeti.exists_differential_eq_and_add_eq_of_homotopyInverse`: a map with a homotopy inverse
  has relative cycles that are relative boundaries.

## References

* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
-/

public section

namespace TauCeti

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- **A comparison of acyclic augmented complexes is a quasi-isomorphism.** Let
`f : M → N` commute with the differentials `dM` and `dN` and with the augmentations `εM` and `εN`,
where `εN` vanishes on boundaries, and let `s` be a cycle of `M` of augmentation `1`. If in both
`M` and `N` a cycle of augmentation zero is a boundary, then every relative cycle `(u, w)` of `f`,
with `dM u = 0` and `f u = dN w`, is a relative boundary `(dM u', f u' + dN w')`. -/
theorem exists_differential_eq_and_add_eq_of_augmentation {dM : M →ₗ[R] M} {dN : N →ₗ[R] N}
    {f : M →ₗ[R] N} {εM : M →ₗ[R] R} {εN : N →ₗ[R] R} (hf : ∀ x, f (dM x) = dN (f x))
    (hεf : ∀ x, εN (f x) = εM x) (hεN : ∀ x, εN (dN x) = 0) {s : M} (hs : dM s = 0)
    (hεs : εM s = 1) (hM : ∀ {u}, dM u = 0 → εM u = 0 → ∃ v, dM v = u)
    (hN : ∀ {w}, dN w = 0 → εN w = 0 → ∃ v, dN v = w) {u : M} {w : N} (hu : dM u = 0)
    (hw : f u = dN w) : ∃ u' w', dM u' = u ∧ f u' + dN w' = w := by
  -- The cycle `u` has augmentation zero, so it is a boundary `dM v`.
  obtain ⟨v, hv⟩ := hM hu (by rw [← hεf, hw, hεN])
  -- Then `z = w - f v` is a cycle; correct its augmentation by a multiple of `s`.
  set z := w - f v with hz
  have hdz : dN (z - f (εN z • s)) = 0 := by
    simp [hz, ← hf, hv, hs, ← hw]
  have hεz : εN (z - f (εN z • s)) = 0 := by
    simp [hεf, hεs]
  obtain ⟨w', hw'⟩ := hN hdz hεz
  refine ⟨v + εN z • s, w', ?_, ?_⟩
  · simp [hv, hs]
  · rw [hw', map_add, hz]
    abel


/-- **Relative cycles compose.** Let `g : K → M` and `f : M → N` commute with the differentials.
If every relative cycle of `g` and every relative cycle of `f` is a relative boundary, then so is
every relative cycle `(u, w)` of `f ∘ g`, with `dK u = 0` and `f (g u) = dN w`: when `g` and `f`
are quasi-isomorphisms, so is their composite. -/
theorem exists_differential_eq_and_comp_add_eq {K : Type*} [AddCommGroup K] [Module R K]
    {dK : K →ₗ[R] K} {dM : M →ₗ[R] M} {dN : N →ₗ[R] N} {g : K →ₗ[R] M} {f : M →ₗ[R] N}
    (hg : ∀ x, g (dK x) = dM (g x)) (hf : ∀ x, f (dM x) = dN (f x))
    (hgrel : ∀ u w, dK u = 0 → g u = dM w → ∃ u' w', dK u' = u ∧ g u' + dM w' = w)
    (hfrel : ∀ u w, dM u = 0 → f u = dN w → ∃ u' w', dM u' = u ∧ f u' + dN w' = w)
    (u : K) (w : N) (hu : dK u = 0) (hw : f (g u) = dN w) :
    ∃ u' w', dK u' = u ∧ f (g u') + dN w' = w := by
  -- The cycle `g u` is a relative cycle of `f`: it bounds some `y` up to `f`.
  obtain ⟨y, v, hy, hv⟩ := hfrel (g u) w (by rw [← hg, hu, map_zero]) hw
  -- Then `(u, y)` is a relative cycle of `g`.
  obtain ⟨u', v', hu', hv'⟩ := hgrel u y hu hy.symm
  refine ⟨u', f v' + v, hu', ?_⟩
  rw [map_add, ← hf, ← add_assoc, ← map_add, hv', hv]

/-- **Relative cycles cancel.** Let `g : K → M` and `f : M → N` commute with the differentials.
If every relative cycle of `g` and every relative cycle of `f ∘ g` is a relative boundary, then so
is every relative cycle `(u, w)` of `f`, with `dM u = 0` and `f u = dN w`: when `g` and `f ∘ g` are
quasi-isomorphisms, so is `f`. -/
theorem exists_differential_eq_and_add_eq_of_comp {K : Type*} [AddCommGroup K] [Module R K]
    {dK : K →ₗ[R] K} {dM : M →ₗ[R] M} {dN : N →ₗ[R] N} {g : K →ₗ[R] M} {f : M →ₗ[R] N}
    (hg : ∀ x, g (dK x) = dM (g x)) (hf : ∀ x, f (dM x) = dN (f x))
    (hgrel : ∀ u w, dK u = 0 → g u = dM w → ∃ u' w', dK u' = u ∧ g u' + dM w' = w)
    (hfgrel : ∀ u w, dK u = 0 → f (g u) = dN w → ∃ u' w', dK u' = u ∧ f (g u') + dN w' = w)
    (u : M) (w : N) (hu : dM u = 0) (hw : f u = dN w) :
    ∃ u' w', dM u' = u ∧ f u' + dN w' = w := by
  -- The cycle `u` is homologous to the image `g v` of a cycle `v`.
  obtain ⟨v, y, hv, hy⟩ := hgrel 0 u (map_zero dK) (by rw [map_zero, hu])
  -- Then `(v, w - f y)` is a relative cycle of the composite.
  obtain ⟨v', y', hv', hy'⟩ := hfgrel v (w - f y) hv
    (by rw [map_sub, ← hf, ← hw, ← hy, map_add, add_sub_cancel_right])
  refine ⟨g v' + y, y', ?_, ?_⟩
  · rw [map_add, ← hg, hv', hy]
  · rw [map_add, add_right_comm, hy', sub_add_cancel]

/-- **Relative cycles cancel on the right.** Let `g : K → M` and `f : M → N` commute with the
differentials. If every relative cycle of `f` and every relative cycle of `f ∘ g` is a relative
boundary, then so is every relative cycle `(u, w)` of `g`, with `dK u = 0` and `g u = dM w`: when
`f` and `f ∘ g` are quasi-isomorphisms, so is `g`. -/
theorem exists_differential_eq_and_add_eq_of_comp_right {K : Type*} [AddCommGroup K]
    [Module R K] {dK : K →ₗ[R] K} {dM : M →ₗ[R] M} {dN : N →ₗ[R] N} {g : K →ₗ[R] M}
    {f : M →ₗ[R] N} (hg : ∀ x, g (dK x) = dM (g x)) (hf : ∀ x, f (dM x) = dN (f x))
    (hfrel : ∀ u w, dM u = 0 → f u = dN w → ∃ u' w', dM u' = u ∧ f u' + dN w' = w)
    (hfgrel : ∀ u w, dK u = 0 → f (g u) = dN w → ∃ u' w', dK u' = u ∧ f (g u') + dN w' = w)
    (u : K) (w : M) (hu : dK u = 0) (hw : g u = dM w) :
    ∃ u' w', dK u' = u ∧ g u' + dM w' = w := by
  -- `(u, f w)` is a relative cycle of the composite.
  obtain ⟨u', v, hu', hv⟩ := hfgrel u (f w) hu (by rw [hw, hf])
  -- Then `(w - g u', v)` is a relative cycle of `f`, and the cycle `w - g u'` is a boundary.
  obtain ⟨w', v', hw', -⟩ := hfrel (w - g u') v (by rw [map_sub, ← hg, hu', hw, sub_self])
    (by rw [map_sub, ← hv, add_sub_cancel_left])
  exact ⟨u', w', hu', by rw [hw', add_sub_cancel]⟩

/-- **Relative cycles only depend on the homotopy class.** Let `f₁, f₂ : M → N` be chain
homotopic, `f₁ x - f₂ x = dN (k x) + k (dM x)`. If every relative cycle of `f₂` is a relative
boundary, then so is every relative cycle `(u, w)` of `f₁`, with `dM u = 0` and `f₁ u = dN w`. -/
theorem exists_differential_eq_and_add_eq_of_homotopy {dM : M →ₗ[R] M} {dN : N →ₗ[R] N}
    {f₁ f₂ k : M →ₗ[R] N} (hk : ∀ x, f₁ x - f₂ x = dN (k x) + k (dM x))
    (hf₂ : ∀ u w, dM u = 0 → f₂ u = dN w → ∃ u' w', dM u' = u ∧ f₂ u' + dN w' = w)
    (u : M) (w : N) (hu : dM u = 0) (hw : f₁ u = dN w) :
    ∃ u' w', dM u' = u ∧ f₁ u' + dN w' = w := by
  have e := sub_eq_iff_eq_add'.1 (hk u)
  rw [hu, map_zero, add_zero] at e
  -- `(u, w - k u)` is a relative cycle of `f₂`.
  obtain ⟨u', w', hu', hw'⟩ := hf₂ u (w - k u) hu (by rw [map_sub, ← hw, e]; abel)
  have e' := sub_eq_iff_eq_add'.1 (hk u')
  rw [hu'] at e'
  have hw'' : w = f₂ u' + dN w' + k u := by rw [hw', sub_add_cancel]
  refine ⟨u', w' - k u', hu', ?_⟩
  rw [e', map_sub, hw'']
  abel

/-- **A map with a homotopy inverse has relative cycles that are relative boundaries.** Let
`g : K → M` and `g' : M → K` commute with the differentials, with `g' ∘ g` and `g ∘ g'` chain
homotopic to the identities through `h` and `h'`. Then every relative cycle `(u, w)` of `g`, with
`dK u = 0` and `g u = dM w`, is a relative boundary `(dK u', g u' + dM w')`: a homotopy
equivalence is a quasi-isomorphism. -/
theorem exists_differential_eq_and_add_eq_of_homotopyInverse {K : Type*} [AddCommGroup K]
    [Module R K] {dK : K →ₗ[R] K} {dM : M →ₗ[R] M} {g : K →ₗ[R] M} {g' : M →ₗ[R] K}
    {h : K →ₗ[R] K} {h' : M →ₗ[R] M} (hg : ∀ x, g (dK x) = dM (g x))
    (hg' : ∀ y, g' (dM y) = dK (g' y)) (hh : ∀ x, g' (g x) - x = dK (h x) + h (dK x))
    (hh' : ∀ y, g (g' y) - y = dM (h' y) + h' (dM y)) (u : K) (w : M) (hu : dK u = 0)
    (hw : g u = dM w) : ∃ u' w', dK u' = u ∧ g u' + dM w' = w := by
  have e₂ := sub_eq_iff_eq_add'.1 (hh u)
  rw [hu, map_zero, add_zero] at e₂
  have e₁ := sub_eq_iff_eq_add'.1 (hh' (g u))
  rw [← hg, hu, map_zero, map_zero, add_zero] at e₁
  -- The defect `y = h' (g u) - g (h u)` is a cycle of `M`.
  set y := h' (g u) - g (h u) with hy
  have hdy : dM y = 0 := by
    rw [hy, map_sub, ← hg, show dK (h u) = g' (g u) - u by rw [e₂]; abel,
      show dM (h' (g u)) = g (g' (g u)) - g u by rw [e₁]; abel, map_sub, sub_self]
  have e₃ := sub_eq_iff_eq_add'.1 (hh' w)
  have e₄ := sub_eq_iff_eq_add'.1 (hh' y)
  rw [hdy, map_zero, add_zero] at e₄
  -- Correcting `g' w - h u` by the cycle `g' y` gives the required primitive of `u`.
  refine ⟨g' w - h u - g' y, h' y - h' w, ?_, ?_⟩
  · rw [map_sub, map_sub, ← hg', ← hg', hdy, map_zero, sub_zero, ← hw, e₂]
    abel
  · rw [map_sub g, map_sub g, e₃, e₄, map_sub dM, hy, ← hw]
    abel

end TauCeti
