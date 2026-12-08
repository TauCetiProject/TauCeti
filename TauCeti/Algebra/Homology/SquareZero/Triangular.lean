/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.WellFoundedSet
public import TauCeti.Algebra.Homology.SquareZero
import TauCeti.LinearAlgebra.Pi.Prod

/-!
# Triangular differentials on products

Let `M i` be modules indexed by a type `ι` carrying a strict order `r`, typically `<` or `>` on
`ℤ`. A linear map `f` from `∏ᵢ M i` to `∏ᵢ N i` is *triangular* with respect to `r`
(`LinearMap.IsTriangular`) when each coordinate `(f x) t` depends only on the coordinates `x t`
and `x s` with `r s t`; for `r = (· < ·)` these are the lower triangular maps. Its *diagonal block*
at `t` (`LinearMap.diagonalBlock`) is the map `M t → N t`, `m ↦ (f (Pi.single t m)) t`. On a
direct product, as opposed to a direct sum, a triangular differential behaves like a differential
on a complete filtered module: the products of the `M s` over the sets `{s | ¬r s t}` form a
filtration whose associated graded pieces are the `M t` with the diagonal blocks as differentials,
and every element is the limit of its truncations.

The main result is the corresponding comparison theorem. If `δ` is a square-zero triangular
endomorphism and its diagonal blocks are exact on a set `T` of indices, closed upwards under `r`
and on which `r` is well-founded, then every cycle of `δ` supported on `T` is the boundary of an
element supported on `T`
(`LinearMap.IsTriangular.exists_apply_eq_of_ker_diagonalBlock_le_range`). The primitive is built
coordinate by coordinate, by well-founded recursion: after solving at the indices `s` with
`r s t`, the remaining error is a cycle vanishing there, so its coordinate at `t` is a cycle of the
diagonal block at `t`, which is a boundary. No finiteness is needed, since the coordinates of a
product can be chosen independently. When `r` is well-founded on all of `ι`, a square-zero
triangular endomorphism with exact diagonal blocks is exact
(`LinearMap.IsTriangular.ker_le_range`).

For chain maps this is the statement that a triangular chain map between products whose
diagonal blocks are quasi-isomorphisms is a quasi-isomorphism, phrased through the mapping cone
`LinearMap.mappingCone`, which is exact exactly for quasi-isomorphisms
(`LinearMap.ker_le_range_mappingCone_iff`): the mapping cone of a triangular chain map is
triangular in the coordinates `A i × B i`, with the mapping cones of the diagonal blocks as its own
diagonal blocks (`LinearMap.IsTriangular.exists_mappingCone_eq`).

This is the algebraic input for truncating infinite mapping cones of Heegaard Floer theory, such
as the integer surgery mapping cone, whose completed versions are direct products
(`TauCeti.Algebra.Homology.SquareZero.SurgeryCone`).

## Main definitions

* `LinearMap.diagonalBlock`: the diagonal block `M t → N t` of a linear map between products.
* `LinearMap.IsTriangular r`: the coordinate of `f x` at `t` depends only on the coordinates of
  `x` at `t` and at the indices `s` with `r s t`.

## Main results

* `LinearMap.IsTriangular.exists_apply_eq_of_ker_diagonalBlock_le_range`: a cycle supported on an
  upward closed well-founded set of indices on which the diagonal blocks are exact is the boundary
  of an element supported there.
* `LinearMap.IsTriangular.ker_le_range`: for a well-founded strict order, exactness of the
  diagonal blocks implies exactness.
* `LinearMap.IsTriangular.exists_mappingCone_eq`: the same for the mapping cone of a triangular
  chain map whose diagonal blocks have exact mapping cones.

## References

* C. A. Weibel, *An Introduction to Homological Algebra*, Section 5.5 (the complete convergence
  theorem for filtered complexes), of which this is the elementary product case.
-/

public section

namespace LinearMap

variable {S ι : Type*} [Ring S]

section Defs

variable {M N P : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module S (M i)]
  [∀ i, AddCommGroup (N i)] [∀ i, Module S (N i)] [∀ i, AddCommGroup (P i)] [∀ i, Module S (P i)]

section DiagonalBlock

variable [DecidableEq ι]

/-- The diagonal block at `t` of a linear map `f` between products: the map `M t → N t` sending
`m` to the coordinate at `t` of `f (Pi.single t m)`. -/
def diagonalBlock (f : (Π i, M i) →ₗ[S] Π i, N i) (t : ι) : M t →ₗ[S] N t :=
  proj t ∘ₗ f ∘ₗ single S M t

@[simp]
theorem diagonalBlock_apply (f : (Π i, M i) →ₗ[S] Π i, N i) (t : ι) (m : M t) :
    f.diagonalBlock t m = f (Pi.single t m) t :=
  (rfl)

@[simp]
theorem diagonalBlock_piMap (g : ∀ i, M i →ₗ[S] N i) (t : ι) :
    (piMap g).diagonalBlock t = g t := by
  ext m
  simp

@[simp]
theorem diagonalBlock_add (f g : (Π i, M i) →ₗ[S] Π i, N i) (t : ι) :
    (f + g).diagonalBlock t = f.diagonalBlock t + g.diagonalBlock t :=
  (rfl)

@[simp]
theorem diagonalBlock_neg (f : (Π i, M i) →ₗ[S] Π i, N i) (t : ι) :
    (-f).diagonalBlock t = -f.diagonalBlock t :=
  (rfl)

end DiagonalBlock

section Triangular

variable (r : ι → ι → Prop)

/-- A linear map `f` between products is *triangular* with respect to a relation `r` on the
indices when the coordinate of `f x` at `t` depends only on the coordinates of `x` at `t` and at
the indices `s` with `r s t`: it vanishes as soon as these coordinates do. For `r = (· < ·)` these
are the lower triangular maps. -/
def IsTriangular (f : (Π i, M i) →ₗ[S] Π i, N i) : Prop :=
  ∀ x t, (∀ s, r s t → x s = 0) → x t = 0 → f x t = 0

variable {r}

theorem isTriangular_iff (f : (Π i, M i) →ₗ[S] Π i, N i) :
    f.IsTriangular r ↔ ∀ x t, (∀ s, r s t → x s = 0) → x t = 0 → f x t = 0 :=
  Iff.rfl

variable (r) in
theorem isTriangular_piMap (g : ∀ i, M i →ₗ[S] N i) : (piMap g).IsTriangular r :=
  fun x t _ hx ↦ by simp [hx]

theorem IsTriangular.add {f g : (Π i, M i) →ₗ[S] Π i, N i} (hf : f.IsTriangular r)
    (hg : g.IsTriangular r) : (f + g).IsTriangular r :=
  fun x t hx hxt ↦ by simp [hf x t hx hxt, hg x t hx hxt]

theorem IsTriangular.neg {f : (Π i, M i) →ₗ[S] Π i, N i} (hf : f.IsTriangular r) :
    (-f).IsTriangular r :=
  fun x t hx hxt ↦ by simp [hf x t hx hxt]

theorem IsTriangular.comp [IsTrans ι r] {g : (Π i, N i) →ₗ[S] Π i, P i}
    {f : (Π i, M i) →ₗ[S] Π i, N i} (hg : g.IsTriangular r) (hf : f.IsTriangular r) :
    (g ∘ₗ f).IsTriangular r :=
  fun x t hx hxt ↦ hg (f x) t (fun s hs ↦ hf x s (fun u hu ↦ hx u (_root_.trans hu hs))
    (hx s hs)) (hf x t hx hxt)

/-- The coordinate at `t` of the image of a triangular map only depends on the coordinates at `t`
and at the indices `s` with `r s t`. -/
theorem IsTriangular.apply_eq_apply {f : (Π i, M i) →ₗ[S] Π i, N i} (hf : f.IsTriangular r)
    {x y : Π i, M i} {t : ι} (hxy : ∀ s, r s t → x s = y s) (hxyt : x t = y t) :
    f x t = f y t := by
  rw [← sub_eq_zero, ← Pi.sub_apply, ← map_sub]
  exact hf _ t (fun s hs ↦ by simp [hxy s hs]) (by simp [hxyt])

variable [DecidableEq ι]

/-- If `x` vanishes at the indices `s` with `r s t`, the coordinate at `t` of the image of `x`
under a triangular map is the diagonal block at `t` applied to the coordinate of `x` at `t`. -/
theorem IsTriangular.apply_eq_diagonalBlock [Std.Irrefl r] {f : (Π i, M i) →ₗ[S] Π i, N i}
    (hf : f.IsTriangular r) {x : Π i, M i} {t : ι} (hx : ∀ s, r s t → x s = 0) :
    f x t = f.diagonalBlock t (x t) := by
  rw [diagonalBlock_apply]
  refine hf.apply_eq_apply (fun s hs ↦ ?_) (by simp)
  simp [hx s hs, (ne_of_irrefl' hs).symm]

/-- The diagonal blocks of a composite of triangular maps are the composites of the diagonal
blocks. -/
theorem IsTriangular.diagonalBlock_comp [IsStrictOrder ι r] {g : (Π i, N i) →ₗ[S] Π i, P i}
    {f : (Π i, M i) →ₗ[S] Π i, N i} (hg : g.IsTriangular r) (hf : f.IsTriangular r) (t : ι) :
    (g ∘ₗ f).diagonalBlock t = g.diagonalBlock t ∘ₗ f.diagonalBlock t := by
  ext m
  rw [diagonalBlock_apply, comp_apply, comp_apply, diagonalBlock_apply]
  refine hg.apply_eq_diagonalBlock fun s hs ↦ hf _ s (fun u hu ↦ ?_) ?_
  · simp [(ne_of_irrefl' (_root_.trans hu hs)).symm]
  · simp [(ne_of_irrefl' hs).symm]

/-- The diagonal blocks of a square-zero triangular endomorphism square to zero. -/
theorem IsTriangular.diagonalBlock_comp_self [IsStrictOrder ι r] {δ : (Π i, M i) →ₗ[S] Π i, M i}
    (hδ : δ.IsTriangular r) (hδδ : δ ∘ₗ δ = 0) (t : ι) :
    δ.diagonalBlock t ∘ₗ δ.diagonalBlock t = 0 := by
  rw [← hδ.diagonalBlock_comp hδ, hδδ]
  rfl

end Triangular

end Defs

section Exact

variable {r : ι → ι → Prop} {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module S (M i)]
  {δ : (Π i, M i) →ₗ[S] Π i, M i}

open Classical in
/-- The truncation of `x` to the indices `s` with `r s t`. -/
private noncomputable def truncBelow (r : ι → ι → Prop) (x : Π i, M i) (t : ι) : Π i, M i :=
  fun s ↦ if r s t then x s else 0

private theorem truncBelow_of_rel {x : Π i, M i} {s t : ι} (h : r s t) :
    truncBelow r x t s = x s := by
  simp [truncBelow, h]

private theorem truncBelow_of_not_rel {x : Π i, M i} {s t : ι} (h : ¬r s t) :
    truncBelow r x t s = 0 := by
  simp [truncBelow, h]

/-- A family can be defined coordinatewise by well-founded recursion along `r` on `T`: its
coordinate at `t ∈ T` is any prescribed function of its truncation below `t`. -/
private theorem exists_eq_truncBelow {T : Set ι} (hwf : T.WellFoundedOn r)
    (G : ∀ t, (Π i, M i) → M t) :
    ∃ w : Π i, M i, (∀ s ∉ T, w s = 0) ∧ ∀ t ∈ T, w t = G t (truncBelow r w t) := by
  classical
  let rT : ι → ι → Prop := fun a b ↦ r a b ∧ a ∈ T ∧ b ∈ T
  have hrT : WellFounded rT := Set.wellFoundedOn_iff.mp hwf
  let F (t : ι) (w : ∀ s, rT s t → M s) : M t :=
    if t ∈ T then G t (fun s ↦ if h : rT s t then w s h else 0) else 0
  let w : Π i, M i := hrT.fix F
  have hw (t : ι) : w t = F t (fun s _ ↦ w s) := hrT.fix_eq F t
  have hwT (s : ι) (hs : s ∉ T) : w s = 0 := by simp [hw s, F, hs]
  refine ⟨w, hwT, fun t ht ↦ ?_⟩
  rw [hw t]
  simp only [F, ht, ↓reduceIte]
  congr 1
  ext s
  by_cases hst : r s t
  · by_cases hs : s ∈ T
    · simp [rT, hst, hs, ht, truncBelow_of_rel hst]
    · simp [rT, hs, truncBelow_of_rel hst, hwT s hs]
  · simp [rT, hst, truncBelow_of_not_rel hst]

variable [DecidableEq ι]

/-- The coordinate at `t` of `δ w` splits into the contribution of the coordinates of `w` below `t`
and the diagonal block at `t`. -/
private theorem IsTriangular.apply_eq_truncBelow_add [IsStrictOrder ι r]
    (hδ : δ.IsTriangular r) (w : Π i, M i) (t : ι) :
    δ w t = δ (truncBelow r w t) t + δ.diagonalBlock t (w t) := by
  have h1 : δ (w - truncBelow r w t) t = δ.diagonalBlock t (w t) := by
    rw [hδ.apply_eq_diagonalBlock fun s hs ↦ by simp [truncBelow_of_rel hs]]
    simp [truncBelow_of_not_rel (irrefl t)]
  rw [← h1, ← Pi.add_apply, ← map_add, add_sub_cancel]

/-- **Exactness of a triangular differential with exact diagonal blocks.** Let `r` be a strict
order on the indices, `δ` a square-zero endomorphism of a product of modules which is triangular
with respect to `r`, and `T` a set of indices, closed upwards under `r` and on which `r` is
well-founded, such that the diagonal block of `δ` at each `t ∈ T` is exact. Then every cycle of
`δ` supported on `T` is the image under `δ` of an element supported on `T`. -/
theorem IsTriangular.exists_apply_eq_of_ker_diagonalBlock_le_range [IsStrictOrder ι r]
    (hδ : δ.IsTriangular r) (hδδ : δ ∘ₗ δ = 0) {T : Set ι}
    (hT : ∀ ⦃s t⦄, r s t → s ∈ T → t ∈ T) (hwf : T.WellFoundedOn r)
    (hexact : ∀ t ∈ T, ker (δ.diagonalBlock t) ≤ range (δ.diagonalBlock t))
    {z : Π i, M i} (hz : δ z = 0) (hzT : ∀ s ∉ T, z s = 0) :
    ∃ w : Π i, M i, (∀ s ∉ T, w s = 0) ∧ δ w = z := by
  classical
  -- A choice of primitives for the cycles of the diagonal blocks over `T`.
  have hpre (t : ι) (m : M t) : ∃ c : M t, t ∈ T → δ.diagonalBlock t m = 0 →
      δ.diagonalBlock t c = m := by
    by_cases h : t ∈ T ∧ δ.diagonalBlock t m = 0
    · obtain ⟨c, hc⟩ := hexact t h.1 h.2
      exact ⟨c, fun _ _ ↦ hc⟩
    · exact ⟨0, fun ht hm ↦ (h ⟨ht, hm⟩).elim⟩
  choose g hg using hpre
  -- The coordinate at `t` corrects the error left by the coordinates below `t`.
  obtain ⟨w, hwT, hw⟩ := exists_eq_truncBelow hwf fun t x ↦ g t (z t - δ x t)
  -- Coordinates outside `T` only see coordinates outside `T`.
  have hout (x : Π i, M i) (hx : ∀ s ∉ T, x s = 0) (t : ι) (ht : t ∉ T) : δ x t = 0 :=
    hδ x t (fun s hs ↦ hx s fun hsT ↦ ht (hT hs hsT)) (hx t ht)
  have htrunc (t : ι) : ∀ s ∉ T, truncBelow r w t s = 0 := fun s hs ↦ by
    by_cases hst : r s t
    · rw [truncBelow_of_rel hst, hwT s hs]
    · rw [truncBelow_of_not_rel hst]
  refine ⟨w, hwT, funext fun t ↦ ?_⟩
  by_cases htT : t ∉ T
  · rw [hout w hwT t htT, hzT t htT]
  rw [not_not] at htT
  -- Well-founded induction along `r` on `T`: `z - δ w` vanishes at every coordinate of `T`.
  suffices H : ∀ t, t ∈ T → (z - δ w) t = 0 from (sub_eq_zero.mp (H t htT)).symm
  intro t ht
  refine hwf.induction (P := fun t ↦ (z - δ w) t = 0) ht fun t ht IH ↦ ?_
  -- The error `y` left by the coordinates below `t` is a cycle vanishing below `t`.
  set y := z - δ (truncBelow r w t) with hy
  have hylt (s : ι) (hst : r s t) : y s = 0 := by
    by_cases hs : s ∈ T
    · have hδs : δ (truncBelow r w t) s = δ w s := hδ.apply_eq_apply
        (fun u hu ↦ truncBelow_of_rel (_root_.trans hu hst)) (truncBelow_of_rel hst)
      simpa [hy, hδs] using IH s hs hst
    · simp [hy, hzT s hs, hout _ (htrunc t) s hs]
  have hyt : δ.diagonalBlock t (z t - δ (truncBelow r w t) t) = 0 := by
    rw [← Pi.sub_apply, ← hy, ← hδ.apply_eq_diagonalBlock hylt, hy, map_sub, hz,
      (congr($hδδ (truncBelow r w t)) : δ (δ _) = 0), sub_zero, Pi.zero_apply]
  rw [Pi.sub_apply, hδ.apply_eq_truncBelow_add, hw t ht, hg t _ ht hyt]
  abel

/-- **A triangular differential with exact diagonal blocks is exact**, for a well-founded strict
order on the indices. -/
theorem IsTriangular.ker_le_range [IsStrictOrder ι r] (hδ : δ.IsTriangular r)
    (hδδ : δ ∘ₗ δ = 0) (hwf : WellFounded r)
    (hexact : ∀ t, ker (δ.diagonalBlock t) ≤ range (δ.diagonalBlock t)) :
    ker δ ≤ range δ := by
  intro z hz
  obtain ⟨w, -, hw⟩ := hδ.exists_apply_eq_of_ker_diagonalBlock_le_range hδδ (T := Set.univ)
    (fun _ _ _ _ ↦ Set.mem_univ _) (Set.wellFoundedOn_univ.mpr hwf) (fun t _ ↦ hexact t) hz
    (by simp)
  exact ⟨w, hw⟩

end Exact

section MappingCone

variable {r : ι → ι → Prop} {A B : ι → Type*} [∀ i, AddCommGroup (A i)] [∀ i, Module S (A i)]
  [∀ i, AddCommGroup (B i)] [∀ i, Module S (B i)]

variable [DecidableEq ι]

private theorem arrowProdEquivProdArrow_single (t : ι) (a : A t) (b : B t) :
    TauCeti.LinearEquiv.arrowProdEquivProdArrow S A B (Pi.single t (a, b)) =
      (Pi.single t a, Pi.single t b) := by
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;>
    · by_cases hi : i = t
      · subst hi
        simp
      · simp [hi]

/-- **A triangular chain map with quasi-isomorphisms as diagonal blocks.** Let `r` be a strict
order on the indices and `f` a chain map between products with square-zero differentials, all
three triangular with respect to `r`, and let `T` be a set of indices, closed upwards under `r`
and on which `r` is well-founded, such that at each `t ∈ T` the mapping cone of the diagonal block
of `f` is exact (that is, the diagonal block is a quasi-isomorphism,
`LinearMap.ker_le_range_mappingCone_iff`). Then every cycle of the mapping cone of `f` supported
on `T` is the boundary of an element supported on `T`. -/
theorem IsTriangular.exists_mappingCone_eq [IsStrictOrder ι r] {dA : (Π i, A i) →ₗ[S] Π i, A i}
    {dB : (Π i, B i) →ₗ[S] Π i, B i} {f : (Π i, A i) →ₗ[S] Π i, B i}
    (hdA : dA.IsTriangular r) (hdB : dB.IsTriangular r) (hf : f.IsTriangular r)
    (hdA₂ : dA ∘ₗ dA = 0) (hdB₂ : dB ∘ₗ dB = 0) (hfd : f ∘ₗ dA = dB ∘ₗ f) {T : Set ι}
    (hT : ∀ ⦃s t⦄, r s t → s ∈ T → t ∈ T) (hwf : T.WellFoundedOn r)
    (hexact : ∀ t ∈ T, ker (mappingCone (dA.diagonalBlock t) (dB.diagonalBlock t)
      (f.diagonalBlock t)) ≤ range (mappingCone (dA.diagonalBlock t) (dB.diagonalBlock t)
        (f.diagonalBlock t)))
    {x : (Π i, A i) × (Π i, B i)} (hx : mappingCone dA dB f x = 0)
    (hxT : ∀ s ∉ T, x.1 s = 0 ∧ x.2 s = 0) :
    ∃ y : (Π i, A i) × (Π i, B i), (∀ s ∉ T, y.1 s = 0 ∧ y.2 s = 0) ∧
      mappingCone dA dB f y = x := by
  let e := TauCeti.LinearEquiv.arrowProdEquivProdArrow S A B
  -- The mapping cone in the coordinates `A i × B i`.
  let δ : (Π i, A i × B i) →ₗ[S] Π i, A i × B i :=
    e.symm.toLinearMap ∘ₗ mappingCone dA dB f ∘ₗ e.toLinearMap
  have hδ : δ.IsTriangular r := fun z t hz hzt ↦ by
    have h1 : dA (fun i ↦ (z i).1) t = 0 := hdA _ t (fun s hs ↦ by simp [hz s hs]) (by simp [hzt])
    have h2 : f (fun i ↦ (z i).1) t = 0 := hf _ t (fun s hs ↦ by simp [hz s hs]) (by simp [hzt])
    have h3 : dB (fun i ↦ (z i).2) t = 0 := hdB _ t (fun s hs ↦ by simp [hz s hs]) (by simp [hzt])
    simp [δ, e, h1, h2, h3]
  have hδδ : δ ∘ₗ δ = 0 := by
    ext z : 1
    have h := LinearMap.congr_fun (mappingCone_comp_self f hdA₂ hdB₂ hfd) (e z)
    rw [comp_apply, LinearMap.zero_apply] at h
    simp only [δ, comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, h,
      map_zero, LinearMap.zero_apply]
  have hblock (t : ι) : δ.diagonalBlock t =
      mappingCone (dA.diagonalBlock t) (dB.diagonalBlock t) (f.diagonalBlock t) := by
    refine LinearMap.ext fun ⟨a, b⟩ ↦ ?_
    simp only [diagonalBlock_apply, δ, comp_apply, LinearEquiv.coe_toLinearMap, e]
    rw [arrowProdEquivProdArrow_single]
    simp
  obtain ⟨w, hwT, hw⟩ := hδ.exists_apply_eq_of_ker_diagonalBlock_le_range hδδ hT hwf
    (fun t ht ↦ by simpa only [hblock] using hexact t ht) (z := e.symm x)
    (by simp [δ, hx]) (fun s hs ↦ by simp [e, (hxT s hs).1, (hxT s hs).2])
  refine ⟨e w, fun s hs ↦ by simp [e, hwT s hs], ?_⟩
  simpa [δ] using congr(e $hw)

end MappingCone

end LinearMap
