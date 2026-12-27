/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.RingTheory.OrzechProperty
public import TauCeti.LinearAlgebra.FixedSubmodule
public import TauCeti.LinearAlgebra.Pi
public import TauCeti.LinearAlgebra.Pi.Map
public import TauCeti.LinearAlgebra.Semisimple
import TauCeti.LinearAlgebra.End.Prod

/-!
# Weak semisimplicity at the eigenvalue one

For an endomorphism `f` of a module `M`, the *invariants* of `f` are its fixed submodule
`f.fixedSubmodule = ker (f - 1)` and its *coinvariants* are the quotient `M ⧸ range (f - 1)`.
Including invariants into `M` and projecting to coinvariants gives the canonical map
`Module.End.invariantCoinvariantMap f`, and `f` is *weakly semisimple* when this map is
bijective. Equivalently `M` is the internal direct sum of `ker (f - 1)` and `range (f - 1)`.

This is the setting of Liu–Tian–Xiao–Zhang–Zhu, where `f` is the action of a topological
generator of a procyclic group on a finite-type `ℤ_p`-module or a finite-dimensional
`ℚ_p`-vector space, and weak semisimplicity makes the invariants of the group map isomorphically
onto its coinvariants. The condition only concerns the eigenvalue one: it is implied by
semisimplicity, but a nonsemisimple endomorphism `f` for which `f - 1` is invertible is weakly
semisimple.

## Main definitions

* `Module.End.invariantCoinvariantMap`: the map from invariants to coinvariants.
* `Module.End.IsWeaklySemisimple`: the invariants-to-coinvariants map is bijective.
* `Module.End.IsWeaklySemisimple.invariantCoinvariantEquiv`: the resulting linear equivalence.

## Main results

* `Module.End.isWeaklySemisimple_iff_isCompl`: weak semisimplicity is the decomposition
  `M = ker (f - 1) ⊕ range (f - 1)`.
* `LinearEquiv.isWeaklySemisimple_iff`: an intertwining linear equivalence preserves it.
* `Module.End.isWeaklySemisimple_prodMap_iff`, `Module.End.isWeaklySemisimple_piMap_iff`: a
  product of endomorphisms is weakly semisimple exactly when every factor is.
* `Module.End.IsSemisimple.isWeaklySemisimple`: semisimple endomorphisms are weakly semisimple,
  since the kernel and range of a semisimple endomorphism are complements
  (`Module.End.IsSemisimple.isCompl_ker_range`).
* `Module.End.isWeaklySemisimple_iff_surjective`: on a finite module over a ring with the Orzech
  property (for instance any commutative ring), surjectivity of the invariants-to-coinvariants
  map already implies bijectivity; in particular vanishing coinvariants force vanishing
  invariants (`Module.End.fixedSubmodule_eq_bot_of_range_sub_one_eq_top`).
* `Module.End.IsWeaklySemisimple.restrict`, `Module.End.IsWeaklySemisimple.mapQ` and
  `Module.End.IsWeaklySemisimple.mapQ_restrict`: on a finite module over a ring with the Orzech
  property, weak semisimplicity passes to invariant submodules, quotients and subquotients. The
  key input is `Module.End.IsWeaklySemisimple.mem_of_sub_one_apply_mem`: on the range of `f - 1`,
  the map `f - 1` is injective modulo any invariant submodule. The finiteness hypothesis cannot be
  dropped (`TauCeti.isWeaklySemisimple_three_rat`,
  `TauCeti.not_isWeaklySemisimple_restrict_three_int`).
* `TauCeti.not_isWeaklySemisimple_toLin'_unipotent`,
  `TauCeti.isWeaklySemisimple_toLin'_jordanBlock_two` and
  `TauCeti.not_isSemisimple_toLin'_jordanBlock_two`: the two-dimensional unipotent Jordan block
  is not weakly semisimple, while the Jordan block with eigenvalue `2` is weakly semisimple
  without being semisimple.

## References

* Y. Liu, Y. Tian, L. Xiao, W. Zhang, X. Zhu, *On the Beilinson–Bloch–Kato conjecture for
  Rankin–Selberg motives*, Invent. Math. 228 (2022), §2.1 (Definition 2.1.2 and the lemmas
  following it).
-/

public section

open LinearMap Submodule

namespace Module.End

section Ring

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- The canonical map from the invariants `ker (f - 1)` of an endomorphism `f` to its
coinvariants `M ⧸ range (f - 1)`: inclusion followed by the quotient map. -/
def invariantCoinvariantMap (f : End R M) : f.fixedSubmodule →ₗ[R] M ⧸ range (f - 1) :=
  (range (f - 1)).mkQ ∘ₗ f.fixedSubmodule.subtype

theorem invariantCoinvariantMap_def (f : End R M) :
    f.invariantCoinvariantMap = (range (f - 1)).mkQ ∘ₗ f.fixedSubmodule.subtype :=
  (rfl)

@[simp]
theorem invariantCoinvariantMap_apply (f : End R M) (x : f.fixedSubmodule) :
    f.invariantCoinvariantMap x = Submodule.Quotient.mk (x : M) :=
  (rfl)

/-- The invariants-to-coinvariants map is injective exactly when no nonzero fixed vector lies in
the range of `f - 1`. -/
theorem injective_invariantCoinvariantMap_iff (f : End R M) :
    Function.Injective f.invariantCoinvariantMap ↔
      Disjoint f.fixedSubmodule (range (f - 1)) := by
  rw [← LinearMap.ker_eq_bot, invariantCoinvariantMap_def, LinearMap.ker_comp, ker_mkQ,
    disjoint_iff_comap_eq_bot]

/-- The invariants-to-coinvariants map is surjective exactly when fixed vectors and the range
of `f - 1` together span the module. -/
theorem surjective_invariantCoinvariantMap_iff (f : End R M) :
    Function.Surjective f.invariantCoinvariantMap ↔
      Codisjoint f.fixedSubmodule (range (f - 1)) := by
  rw [← LinearMap.range_eq_top, invariantCoinvariantMap_def, LinearMap.range_comp, range_subtype,
    map_mkQ_eq_top, codisjoint_iff, sup_comm]

/-- An endomorphism is *weakly semisimple* (at the eigenvalue one) when the canonical map from
its invariants `ker (f - 1)` to its coinvariants `M ⧸ range (f - 1)` is bijective. -/
def IsWeaklySemisimple (f : End R M) : Prop :=
  Function.Bijective f.invariantCoinvariantMap

/-- Unfolding of `Module.End.IsWeaklySemisimple`: the invariants-to-coinvariants map is
bijective. -/
theorem isWeaklySemisimple_iff_bijective (f : End R M) :
    f.IsWeaklySemisimple ↔ Function.Bijective f.invariantCoinvariantMap :=
  Iff.rfl

theorem IsWeaklySemisimple.bijective {f : End R M} (hf : f.IsWeaklySemisimple) :
    Function.Bijective f.invariantCoinvariantMap :=
  hf

theorem IsWeaklySemisimple.injective {f : End R M} (hf : f.IsWeaklySemisimple) :
    Function.Injective f.invariantCoinvariantMap :=
  hf.bijective.injective

theorem IsWeaklySemisimple.surjective {f : End R M} (hf : f.IsWeaklySemisimple) :
    Function.Surjective f.invariantCoinvariantMap :=
  hf.bijective.surjective

/-- Weak semisimplicity is the decomposition `M = ker (f - 1) ⊕ range (f - 1)`. -/
theorem isWeaklySemisimple_iff_isCompl (f : End R M) :
    f.IsWeaklySemisimple ↔ IsCompl f.fixedSubmodule (range (f - 1)) := by
  rw [isWeaklySemisimple_iff_bijective, Function.Bijective, injective_invariantCoinvariantMap_iff,
    surjective_invariantCoinvariantMap_iff, isCompl_iff]

/-- The linear equivalence between the invariants and the coinvariants of a weakly semisimple
endomorphism. -/
noncomputable def IsWeaklySemisimple.invariantCoinvariantEquiv {f : End R M}
    (hf : f.IsWeaklySemisimple) : f.fixedSubmodule ≃ₗ[R] M ⧸ range (f - 1) :=
  LinearEquiv.ofBijective f.invariantCoinvariantMap hf.bijective

@[simp]
theorem IsWeaklySemisimple.invariantCoinvariantEquiv_apply {f : End R M}
    (hf : f.IsWeaklySemisimple) (x : f.fixedSubmodule) :
    hf.invariantCoinvariantEquiv x = Submodule.Quotient.mk (x : M) :=
  (rfl)

@[simp]
theorem IsWeaklySemisimple.toLinearMap_invariantCoinvariantEquiv {f : End R M}
    (hf : f.IsWeaklySemisimple) :
    (hf.invariantCoinvariantEquiv : f.fixedSubmodule →ₗ[R] M ⧸ range (f - 1)) =
      f.invariantCoinvariantMap :=
  (rfl)

/-- The inverse of the invariants-to-coinvariants equivalence sends the class of `x` to the
invariant component of `x` in the decomposition `M = ker (f - 1) ⊕ range (f - 1)`. -/
@[simp]
theorem IsWeaklySemisimple.invariantCoinvariantEquiv_symm_mk {f : End R M}
    (hf : f.IsWeaklySemisimple) (x : M) :
    hf.invariantCoinvariantEquiv.symm (Submodule.Quotient.mk x) =
      f.fixedSubmodule.projectionOnto (range (f - 1))
        ((isWeaklySemisimple_iff_isCompl f).mp hf) x := by
  rw [LinearEquiv.symm_apply_eq, invariantCoinvariantEquiv_apply, Submodule.Quotient.eq,
    coe_projectionOnto_apply]
  exact sub_projection_mem _ x

/-- The identity is weakly semisimple: everything is invariant and the coinvariants are the
whole module. -/
@[simp]
theorem isWeaklySemisimple_one : (1 : End R M).IsWeaklySemisimple := by
  rw [isWeaklySemisimple_iff_isCompl, sub_self, LinearMap.range_zero,
    fixedSubmodule_eq_top_iff.mpr one_eq_id]
  exact isCompl_top_bot

/-- If `f - 1` is invertible, then the invariants and coinvariants of `f` both vanish, so `f` is
weakly semisimple. -/
theorem isWeaklySemisimple_of_isUnit_sub_one {f : End R M} (hf : IsUnit (f - 1)) :
    f.IsWeaklySemisimple := by
  rw [isUnit_iff] at hf
  rw [isWeaklySemisimple_iff_isCompl, fixedSubmodule_eq_ker, ← one_eq_id,
    LinearMap.ker_eq_bot.mpr hf.injective, LinearMap.range_eq_top.mpr hf.surjective]
  exact isCompl_bot_top

/-- An intertwining linear equivalence preserves weak semisimplicity. -/
protected theorem _root_.LinearEquiv.isWeaklySemisimple_iff (f : End R M) (g : End R N)
    (e : M ≃ₗ[R] N) (he : e ∘ₗ f = g ∘ₗ e) :
    f.IsWeaklySemisimple ↔ g.IsWeaklySemisimple := by
  have hrange : (range (f - 1)).map (e : M →ₗ[R] N) = range (g - 1) := by
    have hcomp : (e : M →ₗ[R] N) ∘ₗ (f - 1) = (g - 1) ∘ₗ e := by
      ext x
      simpa using LinearMap.congr_fun he x
    rw [← LinearMap.range_comp, hcomp, LinearMap.range_comp_of_range_eq_top _ e.range]
  rw [isWeaklySemisimple_iff_isCompl, isWeaklySemisimple_iff_isCompl,
    (orderIsoMapComap e).isCompl_iff, orderIsoMapComap_apply, orderIsoMapComap_apply,
    e.map_fixedSubmodule he, hrange]

/-- A product of two endomorphisms is weakly semisimple exactly when both factors are. -/
@[simp]
theorem isWeaklySemisimple_prodMap_iff (f : End R M) (g : End R N) :
    IsWeaklySemisimple (f.prodMap g) ↔ f.IsWeaklySemisimple ∧ g.IsWeaklySemisimple := by
  simp only [isWeaklySemisimple_iff_isCompl, fixedSubmodule_prodMap, Module.End.prodMap_sub_one,
    range_prodMap, isCompl_iff, disjoint_iff, codisjoint_iff, prod_inf_prod, prod_sup_prod,
    prod_eq_bot_iff, prod_eq_top_iff]
  tauto

/-- A componentwise endomorphism of a product is weakly semisimple exactly when every component
is. The index type need not be finite. -/
@[simp]
theorem isWeaklySemisimple_piMap_iff {ι : Type*} {W : ι → Type*} [∀ i, AddCommGroup (W i)]
    [∀ i, Module R (W i)] (g : ∀ i, End R (W i)) :
    IsWeaklySemisimple (LinearMap.piMap g) ↔ ∀ i, (g i).IsWeaklySemisimple := by
  have hsub : LinearMap.piMap g - 1 = LinearMap.piMap fun i ↦ g i - 1 := by
    ext
    simp
  simp only [isWeaklySemisimple_iff_isCompl, fixedSubmodule_eq_ker, ← one_eq_id, hsub, ker_piMap,
    range_piMap, Submodule.isCompl_pi_univ_iff]

/-- If the fixed vectors of `f` and the range of `f - 1` together span `M`, then every vector is
a fixed vector plus a vector in the range of `f - 1`. -/
theorem exists_add_eq_of_codisjoint {f : End R M}
    (h : Codisjoint f.fixedSubmodule (range (f - 1))) (y : M) :
    ∃ k i, f k = k ∧ i ∈ range (f - 1) ∧ k + i = y := by
  obtain ⟨k, i, hk, hi, rfl⟩ := codisjoint_iff_exists_add_eq.mp h y
  exact ⟨k, i, mem_fixedSubmodule_iff.mp hk, hi, rfl⟩

/-- If the fixed vectors of `f` and the range of `f - 1` together span `M`, then `f - 1` maps
its range onto itself. -/
theorem surjective_restrict_sub_one_of_codisjoint {f : End R M}
    (h : Codisjoint f.fixedSubmodule (range (f - 1))) :
    Function.Surjective
      ((f - 1).restrict fun x _ ↦ mem_range_self (f - 1) x : End R (range (f - 1))) := by
  rintro ⟨_, x, rfl⟩
  obtain ⟨k, i, hk, hi, rfl⟩ := exists_add_eq_of_codisjoint h x
  exact ⟨⟨i, hi⟩, Subtype.ext (by simp [hk])⟩

/-- A weakly semisimple endomorphism remains weakly semisimple on an invariant submodule `N`
that contains every vector `x` in the range of `f - 1` with `(f - 1) x ∈ N`. -/
private theorem isWeaklySemisimple_restrict_of_forall {f : End R M} (hf : f.IsWeaklySemisimple)
    {N : Submodule R M} (hN : ∀ x ∈ N, f x ∈ N)
    (hdiv : ∀ x ∈ range (f - 1), (f - 1) x ∈ N → x ∈ N) :
    IsWeaklySemisimple (f.restrict hN) := by
  have hc := (isWeaklySemisimple_iff_isCompl f).mp hf
  rw [isWeaklySemisimple_iff_isCompl]
  constructor
  · rw [Submodule.disjoint_def]
    rintro x hx ⟨y, rfl⟩
    rw [mem_fixedSubmodule_iff] at hx
    refine Subtype.ext (Submodule.disjoint_def.mp hc.disjoint _ ?_ ⟨y, ?_⟩)
    · rw [mem_fixedSubmodule_iff]
      exact congrArg Subtype.val hx
    · simp
  · rw [codisjoint_iff_exists_add_eq]
    rintro ⟨x, hxN⟩
    obtain ⟨k, i, hk, hi, rfl⟩ := exists_add_eq_of_codisjoint hc.codisjoint x
    -- The `range (f - 1)` component `i` lies in `N`, and is the image of some `j ∈ N`.
    have hiN : i ∈ N := hdiv i hi (by simpa [hk] using N.sub_mem (hN _ hxN) hxN)
    obtain ⟨⟨j, hj⟩, hji⟩ := surjective_restrict_sub_one_of_codisjoint hc.codisjoint ⟨i, hi⟩
    replace hji : (f - 1) j = i := congrArg Subtype.val hji
    have hjN : j ∈ N := hdiv j hj (hji ▸ hiN)
    refine ⟨⟨k, by simpa using N.sub_mem hxN hiN⟩, ⟨i, hiN⟩, ?_, ⟨⟨j, hjN⟩, ?_⟩, rfl⟩
    · rw [mem_fixedSubmodule_iff]
      exact Subtype.ext hk
    · exact Subtype.ext (by simpa using hji)

/-- A weakly semisimple endomorphism induces a weakly semisimple endomorphism on the quotient by
an invariant submodule `N` that contains every vector `x` in the range of `f - 1` with
`(f - 1) x ∈ N`. -/
private theorem isWeaklySemisimple_mapQ_of_forall {f : End R M} (hf : f.IsWeaklySemisimple)
    {N : Submodule R M} (hN : N ≤ N.comap f)
    (hdiv : ∀ x ∈ range (f - 1), (f - 1) x ∈ N → x ∈ N) :
    IsWeaklySemisimple (N.mapQ N f hN) := by
  have hc := (isWeaklySemisimple_iff_isCompl f).mp hf
  have hsub (x : M) : (N.mapQ N f hN - 1) (N.mkQ x) = N.mkQ ((f - 1) x) := by simp
  rw [isWeaklySemisimple_iff_isCompl]
  constructor
  · rw [Submodule.disjoint_def]
    rintro _ hx ⟨w, rfl⟩
    obtain ⟨y, rfl⟩ := N.mkQ_surjective w
    -- Replace `y` by its component `y'` in the range of `f - 1`; then `(f - 1) y` is
    -- `(f - 1) y'`, and the class of `(f - 1) ((f - 1) y')` vanishes.
    obtain ⟨k, y', hk, -, rfl⟩ := exists_add_eq_of_codisjoint hc.codisjoint y
    have hz : (f - 1) (k + y') = (f - 1) y' := by simp [hk]
    rw [hsub, hz] at hx ⊢
    have hx' : (N.mapQ N f hN - 1) (N.mkQ ((f - 1) y')) = 0 := by
      rw [mem_fixedSubmodule_iff] at hx
      rw [LinearMap.sub_apply, one_apply_eq_self, hx, sub_self]
    rw [hsub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx'
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hdiv _ (mem_range_self _ _) hx'
  · rw [codisjoint_iff_exists_add_eq]
    rintro ⟨x⟩
    obtain ⟨k, i, hk, ⟨y, rfl⟩, rfl⟩ := exists_add_eq_of_codisjoint hc.codisjoint x
    refine ⟨N.mkQ k, N.mkQ ((f - 1) y), ?_, ⟨N.mkQ y, hsub y⟩, rfl⟩
    rw [mem_fixedSubmodule_iff, Submodule.mkQ_apply, Submodule.mapQ_apply, hk]

end Ring

section Finite

variable {R M : Type*} [Ring R] [OrzechProperty R] [AddCommGroup M] [Module R M]
  [Module.Finite R M]

/-- On a finite module over a ring with the Orzech property, such as any commutative ring, an
endomorphism is weakly semisimple as soon as its invariants-to-coinvariants map is surjective. -/
theorem isWeaklySemisimple_iff_surjective (f : End R M) :
    f.IsWeaklySemisimple ↔ Function.Surjective f.invariantCoinvariantMap := by
  refine ⟨IsWeaklySemisimple.surjective, fun h ↦ ⟨?_, h⟩⟩
  -- `f - 1` maps its range `I` onto itself, since `M = ker (f - 1) + I`. The range is a
  -- finite module, so this surjective endomorphism `ψ` of `I` is injective, and
  -- `ker ψ = ker (f - 1) ⊓ I`.
  rw [surjective_invariantCoinvariantMap_iff] at h
  rw [injective_invariantCoinvariantMap_iff, Submodule.disjoint_def]
  let ψ : End R (range (f - 1)) := (f - 1).restrict fun x _ ↦ mem_range_self (f - 1) x
  have hψ : Function.Surjective ψ := surjective_restrict_sub_one_of_codisjoint h
  intro x hx hxr
  rw [mem_fixedSubmodule_iff] at hx
  have hψx : ψ ⟨x, hxr⟩ = ψ 0 := Subtype.ext (by simp [ψ, hx])
  simpa using congrArg Subtype.val (OrzechProperty.injective_of_surjective_endomorphism ψ hψ hψx)

/-- On a finite module over a ring with the Orzech property, such as any commutative ring,
vanishing coinvariants force vanishing invariants. -/
theorem fixedSubmodule_eq_bot_of_range_sub_one_eq_top {f : End R M}
    (hf : range (f - 1) = ⊤) : f.fixedSubmodule = ⊥ := by
  rw [fixedSubmodule_eq_ker, ← one_eq_id]
  exact LinearMap.ker_eq_bot.mpr
    (OrzechProperty.injective_of_surjective_endomorphism _ (LinearMap.range_eq_top.mp hf))

/-- Let `f` be weakly semisimple on a finite module over a ring with the Orzech property, and let
`N` be an `f`-invariant submodule. Then a vector in the range of `f - 1` whose image under
`f - 1` lies in `N` already lies in `N`: on the range, `f - 1` is invertible modulo `N`. -/
theorem IsWeaklySemisimple.mem_of_sub_one_apply_mem {f : End R M} (hf : f.IsWeaklySemisimple)
    {N : Submodule R M} (hN : ∀ x ∈ N, f x ∈ N) {x : M} (hx : x ∈ range (f - 1))
    (hfx : (f - 1) x ∈ N) : x ∈ N := by
  -- `f - 1` restricts to a surjective endomorphism `ψ` of its range `I`, which preserves
  -- `N' = N ∩ I`. The endomorphism that `ψ` induces on the finite module `I ⧸ N'` is again
  -- surjective, hence injective, and it kills the class of `x`.
  let I := range (f - 1)
  let ψ : End R I := (f - 1).restrict fun y _ ↦ mem_range_self (f - 1) y
  let N' : Submodule R I := N.comap I.subtype
  have hN' : N' ≤ N'.comap ψ := fun y hy ↦ by
    simpa [N', ψ] using N.sub_mem (hN _ hy) hy
  have hψ : Function.Surjective ψ :=
    surjective_restrict_sub_one_of_codisjoint ((isWeaklySemisimple_iff_isCompl f).mp hf).codisjoint
  have hsurj : Function.Surjective (N'.mapQ N' ψ hN') := by
    rw [← LinearMap.range_eq_top, Submodule.range_mapQ, LinearMap.range_eq_top.mpr hψ,
      Submodule.map_top, Submodule.range_mkQ]
  have hinj := OrzechProperty.injective_of_surjective_endomorphism _ hsurj
  have hclass : N'.mapQ N' ψ hN' (N'.mkQ ⟨x, hx⟩) = N'.mapQ N' ψ hN' 0 := by
    rw [Submodule.mkQ_apply, Submodule.mapQ_apply, map_zero, Submodule.Quotient.mk_eq_zero]
    exact hfx
  simpa [N'] using (Submodule.Quotient.mk_eq_zero N').mp (hinj hclass)

/-- On a finite module over a ring with the Orzech property, such as any commutative ring, the
restriction of a weakly semisimple endomorphism to an invariant submodule is weakly semisimple.
The submodule need not be finite. -/
theorem IsWeaklySemisimple.restrict {f : End R M} (hf : f.IsWeaklySemisimple)
    {N : Submodule R M} (hN : ∀ x ∈ N, f x ∈ N) : IsWeaklySemisimple (f.restrict hN) :=
  isWeaklySemisimple_restrict_of_forall hf hN fun _ hx hfx ↦
    hf.mem_of_sub_one_apply_mem hN hx hfx

/-- On a finite module over a ring with the Orzech property, such as any commutative ring, the
endomorphism induced by a weakly semisimple endomorphism on the quotient by an invariant
submodule is weakly semisimple. -/
theorem IsWeaklySemisimple.mapQ {f : End R M} (hf : f.IsWeaklySemisimple) {N : Submodule R M}
    (hN : N ≤ N.comap f) : IsWeaklySemisimple (N.mapQ N f hN) :=
  isWeaklySemisimple_mapQ_of_forall hf hN fun _ hx hfx ↦
    hf.mem_of_sub_one_apply_mem hN hx hfx

/-- On a finite module over a ring with the Orzech property, such as any commutative ring, a
weakly semisimple endomorphism induces a weakly semisimple endomorphism on every invariant
subquotient `N ⧸ P`. Neither `N` nor `P` needs to be finite. -/
theorem IsWeaklySemisimple.mapQ_restrict {f : End R M} (hf : f.IsWeaklySemisimple)
    {N : Submodule R M} (hN : ∀ x ∈ N, f x ∈ N) {P : Submodule R N}
    (hP : P ≤ P.comap (f.restrict hN)) :
    IsWeaklySemisimple (P.mapQ P (f.restrict hN) hP) := by
  -- The restriction to `N` is weakly semisimple, and the divisibility property of the image of
  -- `P` in `M` passes to `P` inside `N`.
  refine isWeaklySemisimple_mapQ_of_forall (hf.restrict hN) hP ?_
  rintro x ⟨y, rfl⟩ hy
  have hPM : ∀ z ∈ P.map N.subtype, f z ∈ P.map N.subtype := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨f.restrict hN z, hP hz, rfl⟩
  have hmem : ((f.restrict hN - 1) y : M) ∈ P.map N.subtype :=
    hf.mem_of_sub_one_apply_mem hPM ⟨y, rfl⟩ ⟨_, hy, by simp⟩
  obtain ⟨z, hz, hzy⟩ := hmem
  rwa [← Subtype.ext hzy]

end Finite

section CommRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- A semisimple endomorphism is weakly semisimple. No finiteness assumption is needed. -/
theorem IsSemisimple.isWeaklySemisimple {f : End R M} (hf : f.IsSemisimple) :
    f.IsWeaklySemisimple := by
  have hg : (f - 1).IsSemisimple := by
    have := (isSemisimple_sub_algebraMap_iff (f := f) (μ := (1 : R))).mpr hf
    rwa [map_one] at this
  rw [isWeaklySemisimple_iff_isCompl, fixedSubmodule_eq_ker, ← one_eq_id]
  exact hg.isCompl_ker_range

end CommRing

end Module.End

namespace TauCeti

open Matrix Module.End

variable {R : Type*} [CommRing R]

/-- The two-dimensional unipotent Jordan block `!![1, 1; 0, 1]` is not weakly semisimple: its
nonzero fixed vector `![1, 0]` maps to zero in the coinvariants. -/
theorem not_isWeaklySemisimple_toLin'_unipotent [Nontrivial R] :
    ¬ IsWeaklySemisimple (toLin' !![(1 : R), 1; 0, 1]) := by
  -- `![1, 0]` is fixed and is the image of `![0, 1]` under `σ - 1`.
  rw [isWeaklySemisimple_iff_isCompl]
  intro h
  have hfix : ![(1 : R), 0] ∈ (toLin' !![(1 : R), 1; 0, 1]).fixedSubmodule := by
    rw [LinearMap.mem_fixedSubmodule_iff]
    ext i
    fin_cases i <;> simp
  have hrange : ![(1 : R), 0] ∈ LinearMap.range (toLin' !![(1 : R), 1; 0, 1] - 1) :=
    ⟨![0, 1], by ext i; fin_cases i <;> simp⟩
  simpa using congrFun (Submodule.disjoint_def.mp h.disjoint _ hfix hrange) 0

/-- The Jordan block `!![2, 1; 0, 2]` is weakly semisimple: `σ - 1` is invertible, so its
invariants and coinvariants both vanish. -/
theorem isWeaklySemisimple_toLin'_jordanBlock_two :
    IsWeaklySemisimple (toLin' !![(2 : R), 1; 0, 2]) := by
  apply isWeaklySemisimple_of_isUnit_sub_one
  have hsub : toLin' !![(2 : R), 1; 0, 2] - 1 = toLinAlgEquiv' !![(1 : R), 1; 0, 1] := by
    ext v i
    fin_cases v <;> fin_cases i <;> simp [toLinAlgEquiv'_apply] <;> norm_num
  rw [hsub]
  refine IsUnit.map _ ?_
  rw [Matrix.isUnit_iff_isUnit_det, det_fin_two_of]
  simp

/-- The Jordan block `!![2, 1; 0, 2]` is not semisimple. Together with
`isWeaklySemisimple_toLin'_jordanBlock_two`, this shows that weak semisimplicity is strictly
weaker than semisimplicity. -/
theorem not_isSemisimple_toLin'_jordanBlock_two [Nontrivial R] :
    ¬ Module.End.IsSemisimple (toLin' !![(2 : R), 1; 0, 2]) := by
  -- Subtracting `2` would leave a semisimple, nonzero nilpotent endomorphism.
  intro h
  have hsub : toLin' !![(2 : R), 1; 0, 2] - algebraMap R (Module.End R (Fin 2 → R)) 2 =
      toLinAlgEquiv' !![(0 : R), 1; 0, 0] := by
    ext v i
    fin_cases v <;> fin_cases i <;> simp [toLinAlgEquiv'_apply]
  have hnil : IsNilpotent (toLinAlgEquiv' !![(0 : R), 1; 0, 0]) := by
    refine IsNilpotent.map ⟨2, ?_⟩ _
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sq]
  have h0 := eq_zero_of_isNilpotent_isSemisimple hnil
    (hsub ▸ isSemisimple_sub_algebraMap_iff.mpr h)
  rw [map_eq_zero_iff _ toLinAlgEquiv'.injective] at h0
  simpa using congrFun (congrFun h0 0) 1

/-- Multiplication by `3` on `ℚ`, viewed as a `ℤ`-module, is weakly semisimple, because `3 - 1`
is invertible on `ℚ`. -/
theorem isWeaklySemisimple_three_rat : IsWeaklySemisimple (3 : Module.End ℤ ℚ) := by
  apply isWeaklySemisimple_of_isUnit_sub_one
  have h (x : ℚ) : ((3 : Module.End ℤ ℚ) - 1) x = 2 * x := by
    rw [LinearMap.sub_apply, Module.End.ofNat_apply, one_apply_eq_self]
    ring
  rw [Module.End.isUnit_iff]
  refine ⟨fun x y hxy ↦ ?_, fun y ↦ ⟨y / 2, ?_⟩⟩
  · rw [h, h] at hxy
    linarith
  · rw [h]
    ring

/-- The restriction of multiplication by `3` on `ℚ` to the invariant submodule
`1 : Submodule ℤ ℚ`, the image of `ℤ`, is not weakly semisimple: it fixes no nonzero vector, but
`1` is not twice an integer. Together with
`TauCeti.isWeaklySemisimple_three_rat`, this shows that `Module.End.IsWeaklySemisimple.restrict`
fails without its finiteness hypothesis. -/
theorem not_isWeaklySemisimple_restrict_three_int
    (hN : ∀ x ∈ (1 : Submodule ℤ ℚ), (3 : Module.End ℤ ℚ) x ∈ (1 : Submodule ℤ ℚ)) :
    ¬ IsWeaklySemisimple ((3 : Module.End ℤ ℚ).restrict hN) := by
  rw [isWeaklySemisimple_iff_isCompl]
  intro hc
  have hfix : ((3 : Module.End ℤ ℚ).restrict hN).fixedSubmodule = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_fixedSubmodule_iff] at hx
    have hx' : (3 : ℚ) * x = x := by
      simpa [Module.End.ofNat_apply] using congrArg Subtype.val hx
    rw [Submodule.mem_bot]
    exact Subtype.ext (by simp only [Submodule.coe_zero]; linarith)
  rw [hfix] at hc
  have hone : (⟨1, Submodule.one_le.mp le_rfl⟩ : (1 : Submodule ℤ ℚ)) ∈
      LinearMap.range ((3 : Module.End ℤ ℚ).restrict hN - 1) := by
    rw [eq_top_of_isCompl_bot hc.symm]
    exact Submodule.mem_top
  obtain ⟨⟨y, hy⟩, hy1⟩ := hone
  obtain ⟨n, rfl⟩ := Submodule.mem_one.mp hy
  have h2 : (3 * n - n : ℚ) = 1 := by
    simpa [Module.End.ofNat_apply] using congrArg Subtype.val hy1
  have h3 : ((2 * n : ℤ) : ℚ) = 1 := by
    push_cast
    linarith
  have : 2 * n = 1 := by exact_mod_cast h3
  omega

end TauCeti
