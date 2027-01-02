/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Convolution
import TauCeti.AlgebraicGeometry.FunctorOfPoints.OpenClosed.Subfunctor

/-!
# Minuscule convolution in rank two and its zero fibre

Let `k` be a commutative ring and `p` a prime. We consider the convolution map of the Witt vector
affine Grassmannian of `GL₂` for `d` *minuscule* steps, that is, for the bounds `μ_i = (1, 0)`.
Since `(1, 0)` is minimal, the steps of a chain `Λ₀, Λ₁, …, Λ_d` are then in relative position
`(1, 0)`. In `TauCeti.AffineGrassmannian.wittBoundedConvolutionGrassmannian` the first lattice `Λ₀`,
which is the standard lattice, is left out. Here we use the chains with this lattice, which are
`TauCeti.AffineGrassmannian.wittBasedBoundedChains`, since equations such as `Λ_d = p ^ m Λ₀`
involve it.

The *zero fibre* of the convolution map of `2 n` steps, which sends a chain to `Λ_{2n}`, is its
fibre over the central lattice `p ^ n Λ₀`. This lattice and `Λ₀` have the same image in the affine
Grassmannian of `PGL₂`, so the zero fibre lies over the base point there.

## Main definitions

* `TauCeti.AffineGrassmannian.wittMinusculeChains`: the chains of minuscule steps in rank two which
  begin with the standard lattice. By `TauCeti.AffineGrassmannian.wittBasedBoundedChainsIso` they
  are the minuscule convolution Grassmannian.
* `TauCeti.AffineGrassmannian.wittMinusculeZeroFiber`: the chains of `2 n` minuscule steps from the
  standard lattice `Λ₀` to `p ^ n Λ₀`.
* `TauCeti.AffineGrassmannian.wittMinusculeZeroFiberIso`: over a perfect algebra `S`, the zero fibre
  is the fibre of `TauCeti.AffineGrassmannian.wittConvolutionMap` over `p ^ n Λ₀`.

## Main results

* `TauCeti.AffineGrassmannian.mem_wittMinusculeChains`: the steps of these chains are in relative
  position `(1, 0)`.
* `TauCeti.AffineGrassmannian.exists_ideal_map_mem_wittMinusculeZeroFiber_iff`: the zero fibre is
  closed.
* `TauCeti.AffineGrassmannian.isFiber_wittMinusculeZeroFiber`: the comparison with the fibre of the
  convolution map.
* `TauCeti.AffineGrassmannian.dimension_wittMinusculeZeroFiber_le`: over a perfect field, the
  dimension of the zero fibre of `2 n` steps is at most `n`.

## References

* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*, Ann. of Math.
  185 (2017), §3.1.3.
-/

public section

open CategoryTheory Matrix TauCeti.CommAlgCat TauCeti.FunctorOfPoints
  TauCeti.FunctorOfPoints.Perfect

namespace TauCeti.AffineGrassmannian

open ProjectiveLattice

universe w u

variable {p : ℕ} [Fact p.Prime] {k : Type u} [CommRing k] {n d : ℕ}
  {S : PerfectFpAlgCat.{w} p k}

local notation "𝕎" => WittVector p

/-! ### Chains of minuscule steps -/

variable (p k d) in
/-- **The chains of `d` minuscule steps** in the Witt vector affine Grassmannian of `GL₂`: the
chains `Λ₀, …, Λ_d` of lattices such that `Λ₀` is the standard lattice, and `Λ_i` and `Λ_{i+1}` are
in relative position `(1, 0)` at every perfect field point. The position `(1, 0)` is minimal, so
that these are the based chains whose steps are bounded by it. -/
noncomputable abbrev wittMinusculeChains : Subfunctor (FunctorToTypes.pi fun _ : Fin (d + 1) ↦
    perfectAlgebraWittLatticeFunctor.{u, w} p 2 k) :=
  wittBasedBoundedChains k fun _ ↦ Pi.single 0 1

/-- The chains of minuscule steps are those with steps of type `(1, 0)` which begin with the
standard lattice. -/
@[simp↓ high]
theorem mem_wittMinusculeChains {Λ : Fin (d + 1) → ProjectiveLattice (𝕎 S.obj)
    (Localization.Away (p : 𝕎 S.obj)) (Fin 2 → Localization.Away (p : 𝕎 S.obj))} :
    Λ ∈ (wittMinusculeChains p k d).obj S ↔
      Λ 0 = standard (𝕎 S.obj) (Localization.Away (p : 𝕎 S.obj)) (Fin 2) ∧
        ∀ i : Fin d, HasWittRelativePosition (Pi.single 0 1) (Λ i.castSucc) (Λ i.succ) :=
  mem_wittBasedBoundedChains.trans <| and_congr_right fun _ ↦ forall_congr' fun _ ↦
    hasWittRelativePositionLE_iff_of_forall_eq_or_eq (m := 0) (by simp [Fin.forall_fin_two])

/-! ### The zero fibre -/

variable (p k n) in
/-- **The zero fibre of the minuscule convolution map** of `2 n` steps, for the Witt vector affine
Grassmannian of `GL₂`: the chains `Λ₀, …, Λ_{2n}` of minuscule steps, beginning with the standard
lattice, such that `Λ₀` and `Λ_{2n}` are in relative position `(n, n)`. By
`TauCeti.AffineGrassmannian.mem_wittMinusculeZeroFiber` the last condition is the equation
`Λ_{2n} = p ^ n Λ₀`, so this is the fibre of the convolution map over the central lattice
`p ^ n Λ₀` (`TauCeti.AffineGrassmannian.isFiber_wittMinusculeZeroFiber`). It lies over the base
point of the affine Grassmannian of `PGL₂` for the composite of the convolution map with the
projection from the affine Grassmannian of `GL₂`. -/
noncomputable def wittMinusculeZeroFiber : Subfunctor (FunctorToTypes.pi fun _ : Fin (2 * n + 1) ↦
    perfectAlgebraWittLatticeFunctor.{u, w} p 2 k) :=
  wittMinusculeChains p k (2 * n) ⊓ wittRelativePositionLELocus (fun (_ : Unit) _ ↦ (n : ℤ))
    (fun _ ↦ FunctorToTypes.pi.π _ 0) fun _ ↦ FunctorToTypes.pi.π _ (Fin.last _)

/-- The zero fibre consists of the chains with steps of type `(1, 0)` from the standard lattice
`Λ₀` to `p ^ n Λ₀`. -/
@[simp↓]
theorem mem_wittMinusculeZeroFiber {Λ : Fin (2 * n + 1) → ProjectiveLattice (𝕎 S.obj)
    (Localization.Away (p : 𝕎 S.obj)) (Fin 2 → Localization.Away (p : 𝕎 S.obj))} :
    Λ ∈ (wittMinusculeZeroFiber p k n).obj S ↔
      Λ 0 = standard (𝕎 S.obj) (Localization.Away (p : 𝕎 S.obj)) (Fin 2) ∧
        (∀ i : Fin (2 * n), HasWittRelativePosition (Pi.single 0 1) (Λ i.castSucc) (Λ i.succ)) ∧
        Λ (Fin.last _) = GeneralLinearGroup.scalar (Fin 2) ((IsLocalization.Away.algebraMap_isUnit
          (S := Localization.Away (p : 𝕎 S.obj)) (p : 𝕎 S.obj)).unit ^ (n : ℤ)) • Λ 0 := by
  have := S.property.perfectRing
  have key (Γ : (FunctorToTypes.pi fun _ : Fin (2 * n + 1) ↦
      perfectAlgebraWittLatticeFunctor p 2 k).obj S) : Γ ∈ (wittMinusculeZeroFiber p k n).obj S ↔
        Γ ∈ (wittMinusculeChains p k (2 * n)).obj S ∧
          HasWittRelativePositionLE (fun _ ↦ (n : ℤ)) (Γ 0) (Γ (Fin.last _)) := by
    rw [wittMinusculeZeroFiber, Subfunctor.min_obj, Set.mem_inter_iff,
      mem_wittRelativePositionLELocus, forall_const, FunctorToTypes.pi.π_app_apply,
      FunctorToTypes.pi.π_app_apply]
  exact (key Λ).trans <| (and_congr mem_wittMinusculeChains <|
    hasWittRelativePositionLE_const_iff S.property.natCast_eq_zero _).trans and_assoc

/-- The zero fibre consists of chains of minuscule steps. -/
theorem wittMinusculeZeroFiber_le_wittMinusculeChains :
    wittMinusculeZeroFiber.{w} p k n ≤ wittMinusculeChains p k (2 * n) :=
  inf_le_left

/-- **The zero fibre of the minuscule convolution map is closed** in the product of affine
Grassmannians. -/
theorem exists_ideal_map_mem_wittMinusculeZeroFiber_iff
    (Λ : (FunctorToTypes.pi fun _ : Fin (2 * n + 1) ↦
      perfectAlgebraWittLatticeFunctor.{u, w} p 2 k).obj S) :
    ∃ I : Ideal S.obj, ∀ {T : PerfectFpAlgCat.{w} p k} (f : S ⟶ T),
      (FunctorToTypes.pi fun _ : Fin (2 * n + 1) ↦
          perfectAlgebraWittLatticeFunctor p 2 k).map f Λ ∈ (wittMinusculeZeroFiber p k n).obj T ↔
        I ≤ RingHom.ker (f.hom.hom : S.obj →+* T.obj) :=
  exists_ideal_map_mem_inf_iff (exists_ideal_map_mem_wittBasedBoundedChains_iff _ Λ)
    (exists_ideal_map_mem_wittRelativePositionLELocus_iff _ _ _ Λ)

/-! ### Comparison with the fibre of the convolution map -/

section Fiber

/-- The central lattice `p ^ m Λ₀` over `W(A)`, for the standard lattice `Λ₀`. -/
local notation "pow•std(" A ", " m ")" => GeneralLinearGroup.scalar (Fin 2)
  (IsUnit.unit (IsLocalization.Away.algebraMap_isUnit
    (S := Localization.Away (p : WittVector p A)) (p : WittVector p A)) ^ (m : ℤ)) •
      standard (WittVector p A) (Localization.Away (p : WittVector p A)) (Fin 2)

/-- A chain of `2 n` minuscule steps lies in the zero fibre exactly when the convolution map sends
it to `p ^ n Λ₀`, for the standard lattice `Λ₀`. -/
theorem val_mem_wittMinusculeZeroFiber_iff
    (x : (wittMinusculeChains p k (2 * n)).toFunctor.obj S) :
    x.val ∈ (wittMinusculeZeroFiber p k n).obj S ↔
      (wittConvolutionMap k fun _ : Fin (2 * n) ↦ (Pi.single 0 1 : Fin 2 → ℤ)).app S
        ((wittBasedBoundedChainsIso p k _).hom.app S x) = pow•std(S.obj, n) := by
  have hx := mem_wittMinusculeChains.1 x.property
  rw [wittConvolutionMap_app_wittBasedBoundedChainsIso_hom, ← hx.1]
  exact mem_wittMinusculeZeroFiber.trans ⟨fun h ↦ h.2.2, fun h ↦ ⟨hx.1, hx.2, h⟩⟩

/-- The map from the zero fibre to the convolution Grassmannian, restricted to algebras over `S`,
removes the first lattice of each chain. -/
private theorem whiskerLeft_homOfLe_comp_app_apply {T : PerfectFpAlgCat.{w} p S.obj}
    (z : (perfectRestrictScalars (algebraMap k S.obj) ⋙
      (wittMinusculeZeroFiber p k n).toFunctor).obj T) :
    (Functor.whiskerLeft (perfectRestrictScalars (algebraMap k S.obj))
        (Subfunctor.homOfLe wittMinusculeZeroFiber_le_wittMinusculeChains ≫
          (wittBasedBoundedChainsIso p k _).hom)).app T z =
      (wittBasedBoundedChainsIso p k _).hom.app _
        ⟨z.val, wittMinusculeZeroFiber_le_wittMinusculeChains _ z.property⟩ := by
  rw [Functor.whiskerLeft_app, NatTrans.comp_app_apply, Subfunctor.homOfLe_app,
    TypeCat.ofHom_apply]

variable (n S) in
/-- **The zero fibre is a fibre of the convolution map.** Over a perfect `k`-algebra `S`, removing
the first lattice identifies `TauCeti.AffineGrassmannian.wittMinusculeZeroFiber` with the fibre of
the minuscule convolution map of `2 n` steps over the lattice `p ^ n Λ₀`, for the standard lattice
`Λ₀` over `S`. -/
theorem isFiber_wittMinusculeZeroFiber :
    IsFiber (wittConvolutionMap k fun _ : Fin (2 * n) ↦ (Pi.single 0 1 : Fin 2 → ℤ))
      (S := S) (pow•std(S.obj, n))
      (Functor.whiskerLeft (perfectRestrictScalars (algebraMap k S.obj))
        (Subfunctor.homOfLe wittMinusculeZeroFiber_le_wittMinusculeChains ≫
          (wittBasedBoundedChainsIso p k _).hom)) where
  injective T := by
    rw [Functor.whiskerLeft_app]
    exact (mono_iff_injective _).1 inferInstance
  mem_range_iff {T y} := by
    have := S.property.perfectRing
    obtain ⟨x, rfl⟩ := (ConcreteCategory.bijective_of_isIso
      ((wittBasedBoundedChainsIso p k _).hom.app _)).2 y
    rw [perfectAlgebraWittLatticeFunctor_map_perfectStructureMap,
      awayNatCastBaseChange_scalar_smul _ _ _ (IsLocalization.Away.algebraMap_isUnit _),
      awayNatCastBaseChange_standard]
    refine Iff.trans ⟨?_, fun h ↦ ⟨⟨x.val, h⟩, whiskerLeft_homOfLe_comp_app_apply _⟩⟩
      (val_mem_wittMinusculeZeroFiber_iff x)
    rintro ⟨z, hz⟩
    rw [whiskerLeft_homOfLe_comp_app_apply] at hz
    rw [← (ConcreteCategory.bijective_of_isIso
      ((wittBasedBoundedChainsIso p k _).hom.app _)).1 hz]
    exact z.property

variable (n S) in
/-- Over a perfect `k`-algebra `S`, the zero fibre is isomorphic to the fibre of the minuscule
convolution map of `2 n` steps over `p ^ n Λ₀`. -/
noncomputable def wittMinusculeZeroFiberIso :
    perfectRestrictScalars (algebraMap k S.obj) ⋙ (wittMinusculeZeroFiber.{w} p k n).toFunctor ≅
      (fiber (wittConvolutionMap k fun _ : Fin (2 * n) ↦ (Pi.single 0 1 : Fin 2 → ℤ))
        (S := S) (pow•std(S.obj, n))).toFunctor :=
  (isFiber_wittMinusculeZeroFiber n S).iso (isFiber_fiber_ι _ _)

/-- The isomorphism `TauCeti.AffineGrassmannian.wittMinusculeZeroFiberIso` removes the first lattice
of a chain. -/
@[simp↓]
theorem wittMinusculeZeroFiberIso_hom_app_val {T : PerfectFpAlgCat.{w} p S.obj}
    (x : (perfectRestrictScalars (algebraMap k S.obj) ⋙
      (wittMinusculeZeroFiber p k n).toFunctor).obj T) :
    ((wittMinusculeZeroFiberIso n S).hom.app T x).val.val = Fin.tail x.val := by
  have h := ConcreteCategory.congr_hom (congr_app
    ((isFiber_wittMinusculeZeroFiber n S).iso_hom_comp (isFiber_fiber_ι _ _)) T) x
  rw [NatTrans.comp_app_apply, whiskerLeft_homOfLe_comp_app_apply, Subfunctor.ι_app,
    TypeCat.ofHom_apply] at h
  rw [wittMinusculeZeroFiberIso, h, wittBasedBoundedChainsIso_hom_app_val]

/-- The inverse of `TauCeti.AffineGrassmannian.wittMinusculeZeroFiberIso` puts the standard lattice
in front of a tuple. -/
@[simp↓]
theorem wittMinusculeZeroFiberIso_inv_app_val {T : PerfectFpAlgCat.{w} p S.obj}
    (x : (fiber (wittConvolutionMap k fun _ : Fin (2 * n) ↦ (Pi.single 0 1 : Fin 2 → ℤ))
      (S := S) (pow•std(S.obj, n))).toFunctor.obj T) :
    ((wittMinusculeZeroFiberIso n S).inv.app T x).val =
      (wittConsStandard p k 2 (2 * n)).app _ x.val.val := by
  have h := wittMinusculeZeroFiberIso_hom_app_val ((wittMinusculeZeroFiberIso n S).inv.app T x)
  rw [Iso.inv_hom_id_app_apply] at h
  rw [wittConsStandard_app_apply, h,
    ← (mem_wittMinusculeZeroFiber.1 ((wittMinusculeZeroFiberIso n S).inv.app T x).property).1]
  exact (Fin.cons_self_tail _).symm

/-- **The dimension of the zero fibre.** Over a perfect field, the zero fibre of the minuscule
convolution map of `2 n` steps has dimension at most `n`. -/
theorem dimension_wittMinusculeZeroFiber_le {K : Type w} [Field K] [Algebra k K]
    (hK : CommAlgCat.isPerfectFpAlgebra p (.of k K)) :
    dimension (perfectRestrictScalars (p := p) (algebraMap k K) ⋙
      (wittMinusculeZeroFiber.{w} p k n).toFunctor) ≤ n := by
  have := hK.perfectRing
  have h₀ : HasWittRelativePosition (fun _ ↦ (n : ℤ))
      (standard (𝕎 K) (Localization.Away (p : 𝕎 K)) (Fin 2)) (pow•std(K, n)) :=
    (hasWittRelativePosition_const_iff hK.natCast_eq_zero _).2 rfl
  have h₁ : Antitone (Pi.single 0 1 : Fin 2 → ℤ) := by
    simp [Fin.antitone_iff_succ_le]
  have h₂ : twoRhoPairing ((∑ _i : Fin (2 * n), Pi.single 0 1 : Fin 2 → ℤ) - fun _ ↦ (n : ℤ)) =
      ((2 * n : ℕ) : ℤ) := by
    rw [twoRhoPairing_def]
    simp [Fin.sum_univ_two, (by decide : Finset.Ioi (0 : Fin 2) = {1}),
      (by decide : Finset.Ioi (1 : Fin 2) = ∅)]
  have h := dimension_fiber_wittConvolutionMap_le (k := k) (hK := hK)
    (μ := fun _ : Fin (2 * n) ↦ Pi.single 0 1) (fun _ ↦ h₁) h₀
  rwa [h₂, ← dimension_congr (wittMinusculeZeroFiberIso n ⟨.of k K, hK⟩), Int.toNat_natCast,
    Nat.mul_div_cancel_left n two_pos] at h

end Fiber

end TauCeti.AffineGrassmannian
