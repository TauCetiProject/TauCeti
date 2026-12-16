/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.Dual
public import TauCeti.Algebra.Coalgebra.Comodule.ContravariantDual
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.Simple

/-!
# Weight spaces of contravariant duals

Let `H` be a Hopf algebra with antipode `S`, let `π : H → R[X]` be a coalgebra morphism to the
monoid algebra of a type `X`, and let `θ` be a coalgebra endomorphism of `H`. Corestriction along
`π` makes a comodule `M` over `H` into a comodule over `R[X]`, that is, an `X`-graded module,
whose graded pieces are the weight spaces of `M`. The contravariant dual
`TauCeti.Comodule.contravariantDual M θ` of a finite projective comodule `M` is its dual comodule
corestricted along `θ`.

This file shows that if `π ∘ θ ∘ S = π`, then contravariant duality preserves weights: the
`x`-weight space of the contravariant dual of `M` is the dual of the `x`-weight space of `M`. The
ordinary dual, by contrast, inverts weights, see
`TauCeti.DiagonalizableGroup.weightSpaceDualEquiv`.

## Group interpretation

Suppose that `H` is the coordinate Hopf algebra of an affine group scheme `G`, that `X` is a
commutative group, so that `R[X]` is the coordinate Hopf algebra of the diagonalizable group
`D(X)` with character group `X`, that `π` is a Hopf algebra morphism and that `θ` is a Hopf
algebra automorphism. Then `π` is the coordinate map of a group homomorphism `D(X) → G`,
corestriction along `π` is restriction of representations of `G` to `D(X)`, and `θ` is the
coordinate map of a group automorphism `σ` of `G`. The contravariant dual of a representation `M`
is the dual space with the action `(g · φ)(m) = φ(τ(g) m)`, where the anti-automorphism
`τ(g) = σ(g)⁻¹` has coordinate map `θ ∘ S`, and the hypothesis `π ∘ θ ∘ S = π` says that `τ`
fixes the image of `D(X)` pointwise. None of these extra assumptions is used by the results of
this file.

## Main results

* `TauCeti.DiagonalizableGroup.mem_weightSpace_contravariantDual_iff_map_antipode_matrixCoefficient`
  assumes no relation between `π`, `θ` and `S`: a functional `φ` has weight `x` in the
  contravariant dual if and only if `π ∘ θ ∘ S` maps each matrix coefficient `c(φ, m)` to
  `φ m • x`.
* `TauCeti.DiagonalizableGroup.mem_weightSpace_contravariantDual_iff`: a functional has weight
  `x` in the contravariant dual if and only if it vanishes on the weight spaces of `M` of all
  other weights.
* `TauCeti.DiagonalizableGroup.weightSpace_contravariantDual_eq_bot_iff`: `M` and its
  contravariant dual have the same weights.
* `TauCeti.DiagonalizableGroup.weightSpaceContravariantDualEquiv`: restriction of functionals
  identifies the `x`-weight space of the contravariant dual with the dual of the `x`-weight space
  of `M`.
* `TauCeti.DiagonalizableGroup.finrank_weightSpace_contravariantDual`: over a field, `M` and its
  contravariant dual have the same weight multiplicities.
* `TauCeti.DiagonalizableGroup.apply_ne_zero_of_mem_weightSpace_contravariantDual`: over a field,
  a nonzero functional of weight `x` does not vanish on a one-dimensional `x`-weight space of
  `M`.
* `TauCeti.DiagonalizableGroup.weightSpace_contravariantDual_eq_top`: if every vector of `M` has
  weight `x`, so does every functional in the contravariant dual.
* `TauCeti.DiagonalizableGroup.weightSpace_contravariantDual_antipodeBialgHom_eq_top`: the case
  of a commutative and cocommutative Hopf algebra with `θ` the antipode, which for the coordinate
  Hopf algebra of a commutative group is `τ` the identity, for instance a character of a torus.
* `TauCeti.DiagonalizableGroup.exists_hom_contravariantDual_eq_smul_of_finrank_weightSpace_eq_one`
  and `TauCeti.DiagonalizableGroup.isSymm_hom_contravariantDual_of_finrank_weightSpace_eq_one`:
  over a field, the morphisms from a simple comodule with a one-dimensional weight space to its
  contravariant dual, that is, the contravariant forms on it, are proportional, and they are
  symmetric when `θ ∘ S` is an involution.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed. (2003), Part II, §§1.16 and
  2.12-2.13.
-/

public section

open scoped TensorProduct
open TauCeti.Comodule

namespace TauCeti.DiagonalizableGroup

section Semiring

variable {R : Type*} [CommSemiring R] {X : Type*}
variable {H : Type*} [Semiring H] [HopfAlgebra R H]
variable {M : Type*} [AddCommMonoid M] [Module R M] [Comodule R H M] [Module.Finite R M]
  [Module.Projective R M]
variable (π : H →ₗc[R] MonoidAlgebra R X) (θ : H →ₗc[R] H)

/-- A functional `φ` has weight `x` in the contravariant dual of `M` if and only if `π ∘ θ ∘ S`
maps each matrix coefficient `c(φ, m)` to `φ m • x`. No relation between `π`, `θ` and the antipode
`S` is assumed. -/
theorem mem_weightSpace_contravariantDual_iff_map_antipode_matrixCoefficient {x : X}
    {φ : Module.Dual R M} :
    (letI : Comodule R H (Module.Dual R M) := contravariantDual M θ
     φ ∈ weightSpace (Module.Dual R M) π x) ↔
      ∀ m, π (θ (HopfAlgebra.antipode R (matrixCoefficient (R := R) (C := H) φ m))) =
        φ m • MonoidAlgebra.single x 1 := by
  let _ : Comodule R H (Module.Dual R M) := contravariantDual M θ
  rw [mem_weightSpace, ← LinearMap.lTensor_def,
    ← (dualTensorHom_bijective (R := R) (M := M) (N := MonoidAlgebra R X)).1.eq_iff,
    LinearMap.ext_iff]
  refine forall_congr' fun m ↦ ?_
  rw [dualTensorHom_apply]
  exact Eq.congr_left (dualTensorHom_lTensor_contravariantDual_coact_apply π.toLinearMap θ φ m)

/-- If `π ∘ θ ∘ S = π`, a functional `φ` has weight `x` in the contravariant dual of `M` if and
only if `π` maps each matrix coefficient `c(φ, m)` to `φ m • x`. -/
theorem mem_weightSpace_contravariantDual_iff_map_matrixCoefficient
    (hθ : ∀ a, π (θ (HopfAlgebra.antipode R a)) = π a) {x : X} {φ : Module.Dual R M} :
    (letI : Comodule R H (Module.Dual R M) := contravariantDual M θ
     φ ∈ weightSpace (Module.Dual R M) π x) ↔
      ∀ m, π (matrixCoefficient (R := R) (C := H) φ m) = φ m • MonoidAlgebra.single x 1 :=
  (mem_weightSpace_contravariantDual_iff_map_antipode_matrixCoefficient π θ).trans
    (forall_congr' fun _ ↦ Eq.congr_left (hθ _))

/-- **Contravariant duality preserves weights.** If `π ∘ θ ∘ S = π`, a functional has weight `x`
in the contravariant dual of `M` if and only if it vanishes on every vector of `M` whose weight is
different from `x`. -/
theorem mem_weightSpace_contravariantDual_iff
    (hθ : ∀ a, π (θ (HopfAlgebra.antipode R a)) = π a) {x : X} {φ : Module.Dual R M} :
    (letI : Comodule R H (Module.Dual R M) := contravariantDual M θ
     φ ∈ weightSpace (Module.Dual R M) π x) ↔
      ∀ y, y ≠ x → ∀ v ∈ weightSpace M π y, φ v = 0 :=
  (mem_weightSpace_contravariantDual_iff_map_matrixCoefficient π θ hθ).trans
    (forall_map_matrixCoefficient_eq_smul_single_iff π)

/-- If `π ∘ θ ∘ S = π`, a functional of weight `x` in the contravariant dual of `M` vanishes on
every vector of `M` of weight `y ≠ x`. -/
theorem apply_eq_zero_of_mem_weightSpace_contravariantDual
    (hθ : ∀ a, π (θ (HopfAlgebra.antipode R a)) = π a) {x y : X} {φ : Module.Dual R M} {v : M}
    (hφ : letI : Comodule R H (Module.Dual R M) := contravariantDual M θ
      φ ∈ weightSpace (Module.Dual R M) π x)
    (hv : v ∈ weightSpace M π y) (hxy : y ≠ x) : φ v = 0 :=
  (mem_weightSpace_contravariantDual_iff π θ hθ).mp hφ y hxy v hv

/-- If `π ∘ θ ∘ S = π`, a functional of weight `x` in the contravariant dual of `M` factors
through the projection of `M` onto its `x`-weight space. -/
theorem apply_weightProj_of_mem_weightSpace_contravariantDual
    (hθ : ∀ a, π (θ (HopfAlgebra.antipode R a)) = π a) {x : X} {φ : Module.Dual R M}
    (hφ : letI : Comodule R H (Module.Dual R M) := contravariantDual M θ
      φ ∈ weightSpace (Module.Dual R M) π x) (m : M) :
    letI : Comodule R (MonoidAlgebra R X) M := Comodule.Corestrict π
    φ (Comodule.weightProj R X M x m) = φ m :=
  apply_weightProj_of_forall_map_matrixCoefficient_eq π
    ((mem_weightSpace_contravariantDual_iff_map_matrixCoefficient π θ hθ).mp hφ) m

/-- **A comodule and its contravariant dual have the same weights.** If `π ∘ θ ∘ S = π`, the
`x`-weight space of the contravariant dual of `M` is zero if and only if the `x`-weight space of
`M` is zero. -/
theorem weightSpace_contravariantDual_eq_bot_iff
    (hθ : ∀ a, π (θ (HopfAlgebra.antipode R a)) = π a) {x : X} :
    (letI : Comodule R H (Module.Dual R M) := contravariantDual M θ
     weightSpace (Module.Dual R M) π x) = ⊥ ↔ weightSpace M π x = ⊥ :=
  letI : Comodule R H (Module.Dual R M) := contravariantDual M θ
  eq_bot_iff_weightSpace_eq_bot π fun _ ↦ mem_weightSpace_contravariantDual_iff π θ hθ

/-- **A character and its contravariant dual have the same weight.** If `π ∘ θ ∘ S = π` and every
vector of `M` has weight `x`, then every functional in the contravariant dual of `M` has weight
`x`. -/
theorem weightSpace_contravariantDual_eq_top
    (hθ : ∀ a, π (θ (HopfAlgebra.antipode R a)) = π a) {x : X} (h : weightSpace M π x = ⊤) :
    (letI : Comodule R H (Module.Dual R M) := contravariantDual M θ
     weightSpace (Module.Dual R M) π x) = ⊤ :=
  letI : Comodule R H (Module.Dual R M) := contravariantDual M θ
  eq_top_of_weightSpace_eq_top π (fun _ ↦ mem_weightSpace_contravariantDual_iff π θ hθ) h

/-- **Contravariant duality preserves weight spaces.** If `π ∘ θ ∘ S = π`, restricting
functionals to the `x`-weight space of `M` identifies the `x`-weight space of the contravariant
dual of `M` with the dual of the `x`-weight space of `M`. -/
noncomputable def weightSpaceContravariantDualEquiv
    (hθ : ∀ a, π (θ (HopfAlgebra.antipode R a)) = π a) (x : X) :
    (letI : Comodule R H (Module.Dual R M) := contravariantDual M θ
     weightSpace (Module.Dual R M) π x) ≃ₗ[R] Module.Dual R (weightSpace M π x) :=
  letI : Comodule R H (Module.Dual R M) := contravariantDual M θ
  LinearEquiv.ofBijective
    ((weightSpace M π x).subtype.dualMap.domRestrict (weightSpace (Module.Dual R M) π x))
    (bijective_domRestrict_dualMap_subtype_weightSpace π
      fun _ ↦ mem_weightSpace_contravariantDual_iff π θ hθ)

/-- Under `TauCeti.DiagonalizableGroup.weightSpaceContravariantDualEquiv`, a functional of weight
`x` in the contravariant dual corresponds to its restriction to the `x`-weight space. -/
@[simp]
theorem weightSpaceContravariantDualEquiv_apply
    (hθ : ∀ a, π (θ (HopfAlgebra.antipode R a)) = π a) (x : X)
    (φ : letI : Comodule R H (Module.Dual R M) := contravariantDual M θ
      weightSpace (Module.Dual R M) π x) (v : weightSpace M π x) :
    weightSpaceContravariantDualEquiv π θ hθ x φ v = (φ : Module.Dual R M) (v : M) :=
  (rfl)

/-- The inverse of `TauCeti.DiagonalizableGroup.weightSpaceContravariantDualEquiv` extends a
functional on the `x`-weight space of `M` to `M` by composing it with the projection onto the
`x`-weight space. -/
@[simp]
theorem coe_weightSpaceContravariantDualEquiv_symm_apply
    (hθ : ∀ a, π (θ (HopfAlgebra.antipode R a)) = π a) (x : X)
    (χ : Module.Dual R (weightSpace M π x)) (m : M) :
    letI : Comodule R (MonoidAlgebra R X) M := Comodule.Corestrict π
    ((weightSpaceContravariantDualEquiv π θ hθ x).symm χ : Module.Dual R M) m =
      χ ⟨Comodule.weightProj R X M x m,
        (weightSpace_eq_comoduleWeightSpace M π x).ge
          (Comodule.weightProj_mem_weightSpace x m)⟩ := by
  rw [← apply_weightProj_of_mem_weightSpace_contravariantDual π θ hθ
    ((weightSpaceContravariantDualEquiv π θ hθ x).symm χ).property m]
  exact LinearMap.congr_fun ((weightSpaceContravariantDualEquiv π θ hθ x).apply_symm_apply χ)
    ⟨_, _⟩

end Semiring

section Field

variable {k : Type*} [Field k] {X : Type*}
variable {H : Type*} [Semiring H] [HopfAlgebra k H]
variable {M : Type*} [AddCommGroup M] [Module k M] [Comodule k H M] [FiniteDimensional k M]

/-- **Contravariant duality preserves weight multiplicities.** Over a field, if `π ∘ θ ∘ S = π`,
the `x`-weight spaces of a finite-dimensional comodule `M` and of its contravariant dual have the
same dimension. -/
theorem finrank_weightSpace_contravariantDual (π : H →ₗc[k] MonoidAlgebra k X)
    (θ : H →ₗc[k] H) (hθ : ∀ a, π (θ (HopfAlgebra.antipode k a)) = π a) (x : X) :
    (letI : Comodule k H (Module.Dual k M) := contravariantDual M θ
     Module.finrank k (weightSpace (Module.Dual k M) π x)) =
      Module.finrank k (weightSpace M π x) :=
  (weightSpaceContravariantDualEquiv π θ hθ x).finrank_eq.trans Subspace.dual_finrank_eq

/-- **A nonzero functional of weight `x` does not vanish on a one-dimensional `x`-weight space.**
Over a field, if `π ∘ θ ∘ S = π` and the `x`-weight space of a finite-dimensional comodule `M` is
the line through `u`, a nonzero functional of weight `x` in the contravariant dual of `M` does
not vanish at `u`: restriction to the `x`-weight space of `M` is injective on such functionals. -/
theorem apply_ne_zero_of_mem_weightSpace_contravariantDual (π : H →ₗc[k] MonoidAlgebra k X)
    (θ : H →ₗc[k] H) (hθ : ∀ a, π (θ (HopfAlgebra.antipode k a)) = π a) {x : X}
    (hx : Module.finrank k (weightSpace M π x) = 1) {φ : Module.Dual k M}
    (hφ : letI : Comodule k H (Module.Dual k M) := contravariantDual M θ
      φ ∈ weightSpace (Module.Dual k M) π x)
    (hφ₀ : φ ≠ 0) {u : M} (hu : u ∈ weightSpace M π x) (hu₀ : u ≠ 0) : φ u ≠ 0 := by
  let _ : Comodule k H (Module.Dual k M) := contravariantDual M θ
  intro h
  have hspan := (finrank_eq_one_iff_of_ne_zero' (⟨u, hu⟩ : weightSpace M π x)
    fun h ↦ hu₀ (congrArg Subtype.val h)).mp hx
  refine hφ₀ (congrArg Subtype.val ((weightSpaceContravariantDualEquiv π θ hθ x).injective
    (a₁ := ⟨φ, hφ⟩) (a₂ := 0) (LinearMap.ext fun w ↦ ?_)))
  obtain ⟨c, rfl⟩ := hspan w
  simp [h]

end Field

section Cocommutative

variable {R : Type*} [CommSemiring R] {X : Type*}
variable {A : Type*} [CommSemiring A] [HopfAlgebra R A] [Coalgebra.IsCocomm R A]
variable {M : Type*} [AddCommMonoid M] [Module R M] [Comodule R A M] [Module.Finite R M]
  [Module.Projective R M]

/-- **A character of a commutative group and its contravariant dual have the same weight.** Let
`A` be a commutative and cocommutative Hopf algebra, so that its antipode is a bialgebra morphism,
and take `θ` to be the antipode, so that `θ ∘ S` is the identity. When `A` is the coordinate Hopf
algebra of a commutative affine group scheme, this is the contravariant dual for the identity,
which is an anti-automorphism `τ` of a commutative group. For this contravariant dual, if every
vector of `M` has weight `x`, then so does every functional; when `X` is a group, in the ordinary
dual they have weight `x⁻¹` (`TauCeti.DiagonalizableGroup.weightSpace_dual_inv_eq_top`). -/
theorem weightSpace_contravariantDual_antipodeBialgHom_eq_top (π : A →ₗc[R] MonoidAlgebra R X)
    {x : X} (h : weightSpace M π x = ⊤) :
    (letI : Comodule R A (Module.Dual R M) :=
      contravariantDual M (TauCeti.HopfAlgebra.antipodeBialgHom (R := R) (A := A)).toCoalgHom
     weightSpace (Module.Dual R M) π x) = ⊤ :=
  weightSpace_contravariantDual_eq_top π _ (fun a ↦ by simp) h

end Cocommutative

/-! ### Simple comodules with a one-dimensional weight space -/

section Simple

variable {k : Type*} [Field k] {X : Type*}
variable {H : Type*} [Semiring H] [HopfAlgebra k H] [Module.Flat k H]
variable {L : Type*} [AddCommGroup L] [Module k L] [Comodule k H L] [FiniteDimensional k L]
  [IsSimpleOrder (Subcomodule k H L)]
variable (π : H →ₗc[k] MonoidAlgebra k X) (θ : H →ₗc[k] H)

/-- **Contravariant forms on a simple comodule with a one-dimensional weight space are
proportional.** Let `L` be a simple comodule over a field whose `x`-weight space is a line, and
suppose that `π ∘ θ ∘ S = π`. Then every morphism from `L` to its contravariant dual is a
multiple of any nonzero one. The field need not be algebraically closed. -/
theorem exists_hom_contravariantDual_eq_smul_of_finrank_weightSpace_eq_one
    (hπ : ∀ a, π (θ (HopfAlgebra.antipode k a)) = π a) {x : X}
    (hx : Module.finrank k (weightSpace L π x) = 1)
    {φ : letI : Comodule k H (Module.Dual k L) := contravariantDual L θ
      Comodule.Hom k H L (Module.Dual k L)} (hφ : φ ≠ 0)
    (ψ : letI : Comodule k H (Module.Dual k L) := contravariantDual L θ
      Comodule.Hom k H L (Module.Dual k L)) :
    ∃ c : k, ψ = c • φ :=
  letI : Comodule k H (Module.Dual k L) := contravariantDual L θ
  exists_eq_smul_of_finrank_weightSpace_eq_one (π := π) (x := x)
    (fun h ↦ zero_ne_one ((Submodule.finrank_eq_zero.mpr h).symm.trans hx))
    ((finrank_weightSpace_contravariantDual π θ hπ x).trans hx) hφ ψ

/-- **Contravariant forms on a simple comodule with a one-dimensional weight space are
symmetric.** Let `L` be a simple comodule over a field whose `x`-weight space is a line, and
suppose that `π ∘ θ ∘ S = π` and that `θ ∘ S` is an involution. Then every morphism `φ` from `L`
to its contravariant dual satisfies `φ v w = φ w v`.

In the group setting, a form `(v, w) ↦ φ v w` with `(g v, w) = (v, τ(g) w)` for an involutive
anti-automorphism `τ` fixing a torus pointwise is symmetric as soon as some weight of the torus
has multiplicity one: the transposed form is again contravariant, hence a multiple `c • φ` of
`φ`, and `c = 1` because `φ` does not vanish at `(u, u)` for a vector `u` spanning the
`x`-weight space. -/
theorem isSymm_hom_contravariantDual_of_finrank_weightSpace_eq_one
    (hπ : ∀ a, π (θ (HopfAlgebra.antipode k a)) = π a)
    (hθ : ∀ a, θ (HopfAlgebra.antipode k (θ (HopfAlgebra.antipode k a))) = a) {x : X}
    (hx : Module.finrank k (weightSpace L π x) = 1)
    (φ : letI : Comodule k H (Module.Dual k L) := contravariantDual L θ
      Comodule.Hom k H L (Module.Dual k L)) :
    letI : Comodule k H (Module.Dual k L) := contravariantDual L θ
    LinearMap.IsSymm (φ.toLinearMap : L →ₗ[k] L →ₗ[k] k) := by
  let _ : Comodule k H (Module.Dual k L) := contravariantDual L θ
  refine LinearMap.isSymm_def.mpr fun v w ↦ ?_
  rw [RingHom.id_apply, Hom.coe_toLinearMap]
  by_cases hφ : φ = 0
  · simp [hφ]
  obtain ⟨u, hu, hu₀⟩ := (Submodule.ne_bot_iff _).mp fun h ↦
    zero_ne_one ((Submodule.finrank_eq_zero.mpr h).symm.trans hx)
  -- The transposed form is a multiple of `φ`; compare the two at `(u, u)`.
  obtain ⟨c, hc⟩ := exists_hom_contravariantDual_eq_smul_of_finrank_weightSpace_eq_one π θ hπ hx
    hφ (φ.contravariantDualFlip hθ)
  have hφu : φ u u ≠ 0 :=
    apply_ne_zero_of_mem_weightSpace_contravariantDual π θ hπ hx (map_mem_weightSpace π φ hu)
      (fun h ↦ hφ (Hom.eq_of_apply_eq hu₀ (by rw [h, Hom.zero_apply]))) hu hu₀
  have hc₁ : c = 1 := by
    have h := Hom.contravariantDualFlip_apply hθ φ u u
    rw [hc, Hom.smul_apply, LinearMap.smul_apply, smul_eq_mul] at h
    exact (mul_eq_right₀ hφu).mp h
  have h := Hom.contravariantDualFlip_apply hθ φ w v
  rw [hc, hc₁, one_smul] at h
  exact h.symm

end Simple

end TauCeti.DiagonalizableGroup
