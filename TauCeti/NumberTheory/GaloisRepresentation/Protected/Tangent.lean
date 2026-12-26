/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.DualNumber
public import TauCeti.NumberTheory.ClassFieldTheory.Local.Duality.Unramified
public import TauCeti.NumberTheory.GaloisRepresentation.Protected
public import TauCeti.NumberTheory.LocalField.Tame.Cohomology
public import TauCeti.RepresentationTheory.OfGL.SpecialLinear
public import TauCeti.RepresentationTheory.OfGL.UpperUnipotent
import TauCeti.Algebra.CharP.LocalRing
import TauCeti.NumberTheory.LocalField.RootsOfUnity.Torsion

/-!
# The tangent line of the unipotent-inertia condition

Let `K` be a nonarchimedean local field with residue characteristic `ℓ`, and let
`ρ : G_K → GL₂(k)` be trivial on wild inertia and send a tame generator `τ` of inertia to
`U = [[1, 1], [0, 1]]`. Let `M` be a discrete `G_K`-module identified with the trace-zero adjoint
`ad⁰ ρ` by an equivariant additive isomorphism `ψ`. A continuous cocycle `c` with values in `M`
gives the first-order lift `(1 + ε c(τ)) U` of `ρ(τ)`. This file proves that the class of `c` is
unramified exactly when this lift still satisfies `(ρ(τ) - 1) ^ 2 = 0`, the condition defining
`TauCeti.Deformation.unipotentInertiaProblem` on the Iwasawa group. Thus the tangent line `L_v`
of this condition, read on `G_K`, is `H¹_ur(K, ad⁰ ρ)`. Under local Tate duality over a finite
extension of `ℚ_ℓ`, the annihilator of `L_v` in `H¹(K, Hom(ad⁰ ρ, μₙ))` is therefore the
unramified subgroup.

For a protected `ρ` over a field of characteristic `p ≠ ℓ, 2`, written in a basis with
`ρ(τ) = U`, the `G_K`-invariants of `ad⁰ ρ` are the matrices `[[0, b], [0, 0]]` with `q b = b`,
where `q = #𝓀[K]`. Hence `H⁰(K, ad⁰ ρ)` and `L_v` have `#k` elements when `q = 1` in `k`, and
are trivial otherwise; in particular they have `#k` elements when `K` contains the `p`-th roots
of unity, or when some arithmetic Frobenius lift acts trivially.

The proof that `L_v = H¹_ur` evaluates at the tame generator: a cocycle that is trivial on wild
inertia is determined on inertia by its value at `τ`
(`TauCeti.TameCohomology.mem_unramifiedH1_iff_evalCoinvariants_eq_zero`), and the image of
`Ad(U) - 1` on trace-zero matrices is the upper triangular matrices, which are also the `Q` with
`((1 + ε Q) U - 1) ^ 2 = 0`. This is the comparison with the full inertia group in continuous
cohomology left open by the discrete form in
`TauCeti.DualNumberLift.sub_one_sq_eq_zero_iff_resNatTrans_app_constDetEquivH1_eq_zero`.

## Main results

* `TauCeti.mem_unramifiedH1_iff_adZero_apply_one_zero_eq_zero`: a class is unramified exactly
  when the lower left entry of its cocycle at `τ` vanishes.
* `TauCeti.mem_unramifiedH1_iff_firstOrderMatrix_sub_one_sq_eq_zero`: `L_v = H¹_ur(K, ad⁰ ρ)`.
* `TauCeti.mem_unramifiedH1_internalHom_iff_forall_firstOrderMatrix_sub_one_sq_eq_zero`: the
  annihilator of `L_v` under local Tate duality is the unramified subgroup.
* `TauCeti.adZeroRepresentation_apply_eq_self_of_isArithFrobeniusLift`: for locally constant `ρ`,
  invariance under inertia and one Frobenius lift gives invariance under `G_K`.
* `MonoidHom.IsProtectedAt.forall_mem_inertiaSubgroup_adZeroRepresentation_apply_eq_self_iff`,
  `MonoidHom.IsProtectedAt.commute_apply_iff_of_isArithFrobeniusLift` and
  `MonoidHom.IsProtectedAt.forall_adZeroRepresentation_apply_eq_self_iff`: the inertia
  invariants, the action of Frobenius on them, and the invariants of `ad⁰ ρ` for protected `ρ`.
* `MonoidHom.IsProtectedAt.natCard_H0_eq` and `MonoidHom.IsProtectedAt.natCard_unramifiedH1_eq`:
  the sizes of `H⁰(K, ad⁰ ρ)` and `L_v`.
* `MonoidHom.IsProtectedAt.natCard_unramifiedH1_eq_natCard_of_hasEnoughRootsOfUnity` and
  `MonoidHom.IsProtectedAt.natCard_unramifiedH1_eq_natCard_of_apply_eq_one`: `L_v` has `#k`
  elements when `μ_p ⊂ K` or when Frobenius acts trivially.

## References

* CaptainSude (pseudonymous), *Every elliptic curve over a CM number field is modular*,
  GitHub release v1.0.0 (2026), Lemmas 3.1 and 3.2.
* J. S. Milne, *Arithmetic Duality Theorems*, second edition, Theorem I.2.6.
-/

public section

open Matrix Matrix.GeneralLinearGroup TauCeti TauCeti.ContCohomology
open scoped DualNumber ValuativeRel

namespace TauCeti

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {k : Type*} [CommRing k]

section Invariants

variable {n : Type*} [Fintype n] [DecidableEq n] {ρ : Field.absoluteGaloisGroup K →* GL n k}

/-- **Invariance under inertia and Frobenius.** For a locally constant `ρ : G_K → GL_n(k)`, a
trace-zero matrix fixed by inertia and by one arithmetic Frobenius lift is fixed by all of
`G_K`. -/
theorem adZeroRepresentation_apply_eq_self_of_isArithFrobeniusLift (hc : IsLocallyConstant ρ)
    {φ : Field.absoluteGaloisGroup K} (hφ : IsArithFrobeniusLift K φ)
    {X : LinearMap.ker (traceLinearMap n k k)}
    (hI : ∀ σ ∈ inertiaSubgroup K, adZeroRepresentation ρ σ X = X)
    (hX : adZeroRepresentation ρ φ X = X) (σ : Field.absoluteGaloisGroup K) :
    adZeroRepresentation ρ σ X = X := by
  -- The stabilizer of `X` is open, hence closed, and contains inertia and `φ`.
  let S : Subgroup (Field.absoluteGaloisGroup K) :=
    { carrier := {σ | adZeroRepresentation ρ σ X = X}
      mul_mem' := fun {σ σ'} hσ hσ' ↦ by
        simp only [Set.mem_ofPred_eq, map_mul, mul_apply_eq_comp] at hσ hσ' ⊢
        rw [hσ', hσ]
      one_mem' := by simp
      inv_mem' := fun {σ} hσ ↦ by
        simp only [Set.mem_ofPred_eq] at hσ ⊢
        conv_lhs => rw [← hσ]
        rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self] }
  -- Membership in `S` unfolds to its defining equation.
  have hker : ρ.ker ≤ S := fun σ hσ ↦ by
    change adZeroRepresentation ρ σ X = X
    rw [adZeroRepresentation_eq_one_of_mem_center ρ
      (by rw [MonoidHom.mem_ker.1 hσ]; exact one_mem _), one_apply_eq_self]
  have hS : IsClosed (S : Set (Field.absoluteGaloisGroup K)) :=
    S.isClosed_of_isOpen (Subgroup.isOpen_mono hker (by rw [MonoidHom.coe_ker]; exact hc {1}))
  exact (Subgroup.topologicalClosure_minimal _ (sup_le (Subgroup.zpowers_le.2 hX) hI) hS)
    (hφ.topologicalClosure_zpowers_sup_inertiaSubgroup ▸ Subgroup.mem_top σ)

end Invariants

section Tangent

variable {ρ : Field.absoluteGaloisGroup K →* GL (Fin 2) k} {M : Type*} [AddCommGroup M]
  [TopologicalSpace M] [IsTopologicalAddGroup M] [DiscreteTopology M]
  [DistribMulAction (AbsoluteGaloisGroup K) M] [ContinuousSMul (AbsoluteGaloisGroup K) M]
  {ψ : M ≃+ LinearMap.ker (traceLinearMap (Fin 2) k k)}
  (hψ : ∀ (σ : Field.absoluteGaloisGroup K) (m : M),
    ψ (absoluteGaloisGroupRestrictEquiv K σ • m) = adZeroRepresentation ρ σ (ψ m))
  (hw : wildInertiaSubgroup K ≤ ρ.ker) (hM : ∀ m : M, ringChar 𝓀[K] • m = 0 → m = 0)
  (h2 : IsUnit (2 : k)) {τ : inertiaSubgroup K}
  (hτ : (Subgroup.zpowers (inertiaTameCharacter K τ)).topologicalClosure = ⊤)
  (hρτ : ρ τ = upperRightHom 1)

include hψ hw hM h2 hτ hρτ

/-- **Unramified classes of `ad⁰ ρ` at a transvection.** If `ρ` is trivial on wild inertia and
sends a tame generator `τ` to `U = [[1, 1], [0, 1]]`, and `M ≅ ad⁰ ρ` has no residue
characteristic torsion, then the class of a cocycle `c` is unramified exactly when the lower left
entry of `c(τ)` vanishes. -/
theorem mem_unramifiedH1_iff_adZero_apply_one_zero_eq_zero (c : Z1 (AbsoluteGaloisGroup K) M) :
    (c : H1 (AbsoluteGaloisGroup K) M) ∈ unramifiedH1 K M ↔
      (ψ ((c : AbsoluteGaloisGroup K → M)
        (absoluteGaloisGroupRestrictEquiv K (τ : Field.absoluteGaloisGroup K))) :
          Matrix (Fin 2) (Fin 2) k) 1 0 = 0 := by
  have hP (g : Field.absoluteGaloisGroup K) (hg : g ∈ wildInertiaSubgroup K) (m : M) :
      absoluteGaloisGroupRestrictEquiv K g • m = m := ψ.injective <| by
    rw [hψ, adZeroRepresentation_eq_one_of_mem_center ρ
      (by rw [MonoidHom.mem_ker.1 (hw hg)]; exact one_mem _), one_apply_eq_self]
  rw [TameCohomology.mem_unramifiedH1_iff_evalCoinvariants_eq_zero hP hM τ hτ,
    H1.evalCoinvariants_mk_eq_zero_iff,
    ← mem_range_adZeroRepresentation_sub_one_iff_of_upperRightHom ρ hρτ h2]
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨ψ m, by rw [← hm, map_sub, hψ, LinearMap.sub_apply, one_apply_eq_self]⟩
  · rintro ⟨X, hX⟩
    refine ⟨ψ.symm X, ψ.injective ?_⟩
    rw [map_sub, hψ, ψ.apply_symm_apply, ← hX, LinearMap.sub_apply, one_apply_eq_self]

/-- **The tangent line of the unipotent-inertia condition is the unramified line** (`L_v =
H¹_ur(K, ad⁰ ρ)`). If `ρ` is trivial on wild inertia and sends a tame generator `τ` to
`U = [[1, 1], [0, 1]]`, and `M ≅ ad⁰ ρ` has no residue characteristic torsion, then the class of a
cocycle `c` is unramified exactly when the first-order lift `(1 + ε c(τ)) ρ(τ)` of `ρ(τ)` still
satisfies `(ρ(τ) - 1) ^ 2 = 0`. -/
theorem mem_unramifiedH1_iff_firstOrderMatrix_sub_one_sq_eq_zero
    (c : Z1 (AbsoluteGaloisGroup K) M) :
    (c : H1 (AbsoluteGaloisGroup K) M) ∈ unramifiedH1 K M ↔
      ((firstOrderMatrix (ρ τ) (ψ ((c : AbsoluteGaloisGroup K → M)
        (absoluteGaloisGroupRestrictEquiv K (τ : Field.absoluteGaloisGroup K)))) :
          Matrix (Fin 2) (Fin 2) k[ε]) - 1) ^ 2 = 0 := by
  rw [mem_unramifiedH1_iff_adZero_apply_one_zero_eq_zero hψ hw hM h2 hτ hρτ, hρτ,
    firstOrderMatrix_upperRightHom_sub_one_sq_eq_zero_iff]
  -- Membership in the kernel of the trace is the vanishing of the trace.
  exact (and_iff_left (ψ _).property).symm

end Tangent

section Duality

variable {ρ : Field.absoluteGaloisGroup K →* GL (Fin 2) k} (ℓ : ℕ) [Fact ℓ.Prime]
  [FinitePadicExtension K ℓ] {n : ℕ} [NeZero n] {M : Type}
  [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction (AbsoluteGaloisGroup K) M] [ContinuousSMul (AbsoluteGaloisGroup K) M]
  [Finite M] {ψ : M ≃+ LinearMap.ker (traceLinearMap (Fin 2) k k)}

/-- **The annihilator of the tangent line.** Over a finite extension `K` of `ℚ_ℓ`, let `ρ` be
trivial on wild inertia and send a tame generator `τ` to `U = [[1, 1], [0, 1]]`, and let
`M ≅ ad⁰ ρ` be finite of order prime to `ℓ` and killed by `n ≠ 0`. A class in
`H¹(K, Hom(M, μₙ))` is unramified exactly when it pairs to zero under local Tate duality with every
class whose first-order lift at `τ` satisfies `(ρ(τ) - 1) ^ 2 = 0`. -/
theorem mem_unramifiedH1_internalHom_iff_forall_firstOrderMatrix_sub_one_sq_eq_zero
    (hψ : ∀ (σ : Field.absoluteGaloisGroup K) (m : M),
      ψ (absoluteGaloisGroupRestrictEquiv K σ • m) = adZeroRepresentation ρ σ (ψ m))
    (hw : wildInertiaSubgroup K ≤ ρ.ker) (h2 : IsUnit (2 : k)) {τ : inertiaSubgroup K}
    (hτ : (Subgroup.zpowers (inertiaTameCharacter K τ)).topologicalClosure = ⊤)
    (hρτ : ρ τ = upperRightHom 1) (hℓM : ¬ ℓ ∣ Nat.card M) (hnM : ∀ m : M, n • m = 0)
    (y : H1 (AbsoluteGaloisGroup K) (InternalHom (AbsoluteGaloisGroup K) M (KummerCoeff K n))) :
    y ∈ unramifiedH1 K (InternalHom (AbsoluteGaloisGroup K) M (KummerCoeff K n)) ↔
      ∀ c : Z1 (AbsoluteGaloisGroup K) M,
        ((firstOrderMatrix (ρ τ) (ψ ((c : AbsoluteGaloisGroup K → M)
          (absoluteGaloisGroupRestrictEquiv K (τ : Field.absoluteGaloisGroup K)))) :
            Matrix (Fin 2) (Fin 2) k[ε]) - 1) ^ 2 = 0 →
          dualityMap1 (AbsoluteGaloisGroup K) M (KummerCoeff K n) c y = 0 := by
  have := charP_residueField K ℓ
  -- An element killed by `ℓ` has order dividing `ℓ`, which is prime to `#M`.
  have hM (m : M) (hm : ringChar 𝓀[K] • m = 0) : m = 0 := by
    rw [ringChar.eq 𝓀[K] ℓ] at hm
    by_contra hne
    exact hℓM (addOrderOf_eq_prime hm hne ▸ addOrderOf_dvd_natCard m)
  rw [ClassFieldTheory.mem_unramifiedH1_internalHom_iff_forall_dualityMap1_eq_zero ℓ hℓM hnM]
  refine ⟨fun h c hc ↦ h _
    ((mem_unramifiedH1_iff_firstOrderMatrix_sub_one_sq_eq_zero hψ hw hM h2 hτ hρτ c).2 hc),
    fun h x hx ↦ ?_⟩
  induction x using QuotientAddGroup.induction_on with
  | H c => exact h c ((mem_unramifiedH1_iff_firstOrderMatrix_sub_one_sq_eq_zero hψ hw hM h2 hτ
      hρτ c).1 hx)

end Duality

end TauCeti

namespace MonoidHom.IsProtectedAt

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p]
  {ρ : Field.absoluteGaloisGroup K →* GL (Fin 2) k}
  (h : ρ.IsProtectedAt (inertiaSubgroup K)) (hc : IsLocallyConstant ρ)
  (hp : p.Coprime (ringChar 𝓀[K])) (h2 : (2 : k) ≠ 0) {τ : inertiaSubgroup K}
  (hτ : (Subgroup.zpowers (inertiaTameCharacter K τ)).topologicalClosure = ⊤)
  (hρτ : ρ τ = upperRightHom 1)

include h hc hp h2 hτ hρτ

/-- **Inertia invariants of the trace-zero adjoint of a protected representation.** Let `ρ` be
locally constant and protected, over a field of characteristic `p` prime to the residue
characteristic with `2 ≠ 0`, and written in a basis in which a tame generator `τ` acts by
`U = [[1, 1], [0, 1]]`. A trace-zero matrix is fixed by inertia exactly when it is
`[[0, b], [0, 0]]`. -/
theorem forall_mem_inertiaSubgroup_adZeroRepresentation_apply_eq_self_iff
    (X : LinearMap.ker (traceLinearMap (Fin 2) k k)) :
    (∀ σ ∈ inertiaSubgroup K, adZeroRepresentation ρ σ X = X) ↔
      ∃ b : k, (X : Matrix (Fin 2) (Fin 2) k) = !![0, b; 0, 0] := by
  have hτX := adZeroRepresentation_apply_eq_self_iff_of_upperUnipotent ρ
    (by rw [hρτ, upperRightHom_apply]) (mem_nonZeroDivisors_of_ne_zero h2) X
  refine ⟨fun hX ↦ hτX.1 (hX τ τ.property), fun hb σ hσ ↦ ?_⟩
  -- The inertia image is generated by `ρ(τ)`, which fixes `X`.
  obtain ⟨j, hj⟩ : ρ σ ∈ Subgroup.zpowers (ρ τ) := by
    rw [← (h.map_inertiaSubgroup_eq_zpowers_and_isConj hc hp
      (topologicalClosure_zpowers_inertiaPadicTameCharacter_eq_top hp hτ)).1]
    exact ⟨σ, hσ, rfl⟩
  rw [adZeroRepresentation_apply_eq_self_iff, ← hj]
  exact ((adZeroRepresentation_apply_eq_self_iff ρ τ X).1 (hτX.2 hb)).units_zpow_left j

omit h2 hτ in
/-- **Frobenius on the inertia invariants.** Let `ρ` be locally constant and protected, over a
field of characteristic `p` prime to the residue characteristic, and written in a basis in which
an inertia element `τ` acts by `U = [[1, 1], [0, 1]]`. An arithmetic Frobenius lift commutes with
`[[0, b], [0, 0]]` exactly when `q b = b`, where `q = #𝓀[K]`. -/
theorem commute_apply_iff_of_isArithFrobeniusLift {φ : Field.absoluteGaloisGroup K}
    (hφ : IsArithFrobeniusLift K φ) (b : k) :
    Commute (ρ φ : Matrix (Fin 2) (Fin 2) k) !![0, b; 0, 0] ↔ (Nat.card 𝓀[K] : k) * b = b := by
  obtain ⟨hF, hq⟩ := h.frobenius_entries hc hp (P := 1) (by rw [map_one]; exact hρτ) hφ
  simp only [map_one, MulAut.one_apply] at hF hq
  have hd : ρ φ 1 1 ≠ 0 := d_ne_zero_of_c_eq_zero hF
  have ha : ρ φ 0 0 = Nat.card 𝓀[K] * ρ φ 1 1 := by rw [← hq, div_mul_cancel₀ _ hd]
  -- Frobenius is upper triangular with diagonal ratio `q`.
  obtain ⟨d, c, hd', hFm⟩ : ∃ d c : k, d ≠ 0 ∧
      (ρ φ : Matrix (Fin 2) (Fin 2) k) = !![Nat.card 𝓀[K] * d, c; 0, d] := by
    refine ⟨_, (ρ φ : Matrix (Fin 2) (Fin 2) k) 0 1, hd, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hF, ha]
  rw [Commute, SemiconjBy, hFm]
  simp only [Matrix.mul_fin_two, mul_zero, zero_mul, add_zero, zero_add,
    EmbeddingLike.apply_eq_iff_eq, Matrix.vecCons_inj, and_true, true_and]
  rw [mul_right_comm]
  exact mul_left_inj' hd'

/-- **Invariants of the trace-zero adjoint of a protected representation.** Let `ρ` be locally
constant and protected, over a field of characteristic `p` prime to the residue characteristic
with `2 ≠ 0`, and written in a basis in which a tame generator `τ` acts by
`U = [[1, 1], [0, 1]]`. A trace-zero matrix is fixed by all of `G_K` exactly when it is
`[[0, b], [0, 0]]` with `q b = b`, where `q = #𝓀[K]`. -/
theorem forall_adZeroRepresentation_apply_eq_self_iff
    (X : LinearMap.ker (traceLinearMap (Fin 2) k k)) :
    (∀ σ, adZeroRepresentation ρ σ X = X) ↔
      ∃ b : k, (X : Matrix (Fin 2) (Fin 2) k) = !![0, b; 0, 0] ∧
        (Nat.card 𝓀[K] : k) * b = b := by
  have hI := h.forall_mem_inertiaSubgroup_adZeroRepresentation_apply_eq_self_iff hc hp h2 hτ hρτ X
  obtain ⟨φ, hφ⟩ := exists_isArithFrobeniusLift K
  have hφX := h.commute_apply_iff_of_isArithFrobeniusLift hc hp hρτ hφ
  constructor
  · intro hX
    obtain ⟨b, hb⟩ := hI.1 fun σ _ ↦ hX σ
    refine ⟨b, hb, (hφX b).1 ?_⟩
    rw [← hb, ← adZeroRepresentation_apply_eq_self_iff]
    exact hX φ
  · rintro ⟨b, hb, hqb⟩
    refine adZeroRepresentation_apply_eq_self_of_isArithFrobeniusLift hc hφ (hI.2 ⟨b, hb⟩) ?_
    rw [adZeroRepresentation_apply_eq_self_iff, hb]
    exact (hφX b).2 hqb

variable {M : Type*} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DiscreteTopology M] [DistribMulAction (AbsoluteGaloisGroup K) M]
  [ContinuousSMul (AbsoluteGaloisGroup K) M] {ψ : M ≃+ LinearMap.ker (traceLinearMap (Fin 2) k k)}
  (hψ : ∀ (σ : Field.absoluteGaloisGroup K) (m : M),
    ψ (absoluteGaloisGroupRestrictEquiv K σ • m) = adZeroRepresentation ρ σ (ψ m))

include hψ

/-- **The tangent line at a protected place is the unramified line** (`L_v = H¹_ur(K, ad⁰ ρ)`).
For `ρ` locally constant and protected over a field of characteristic `p` prime to the residue
characteristic with `2 ≠ 0`, written in a basis in which a tame generator `τ` acts by
`U = [[1, 1], [0, 1]]`, and for `M ≅ ad⁰ ρ`, the class of a cocycle `c` is unramified exactly
when the first-order lift `(1 + ε c(τ)) ρ(τ)` still satisfies `(ρ(τ) - 1) ^ 2 = 0`. -/
theorem mem_unramifiedH1_iff_firstOrderMatrix_sub_one_sq_eq_zero
    (c : ContCohomology.Z1 (AbsoluteGaloisGroup K) M) :
    (c : ContCohomology.H1 (AbsoluteGaloisGroup K) M) ∈ unramifiedH1 K M ↔
      ((firstOrderMatrix (ρ τ) (ψ ((c : AbsoluteGaloisGroup K → M)
        (absoluteGaloisGroupRestrictEquiv K (τ : Field.absoluteGaloisGroup K)))) :
          Matrix (Fin 2) (Fin 2) k[ε]) - 1) ^ 2 = 0 := by
  have hpℓ : ¬ p ∣ ringChar 𝓀[K] := fun hd ↦ (Fact.out : p.Prime).one_lt.ne' (hp.eq_one_of_dvd hd)
  have hw : wildInertiaSubgroup K ≤ ρ.ker := wildInertiaSubgroup_le_ker_of_pow_eq_one hc hp
    fun σ hσ ↦ by
      simpa using h.pow_eq_one (r := 1) (by simpa using (Fact.out : p.Prime).two_le) σ hσ
  -- Multiplication by the residue characteristic is injective on `ad⁰ ρ`, since it is a nonzero
  -- scalar of `k`.
  have hM (m : M) (hm : ringChar 𝓀[K] • m = 0) : m = 0 := by
    rw [← ψ.map_eq_zero_iff] at hm ⊢
    rw [map_nsmul, ← Nat.cast_smul_eq_nsmul k, smul_eq_zero] at hm
    exact hm.resolve_left ((CharP.cast_eq_zero_iff k p _).not.2 hpℓ)
  exact TauCeti.mem_unramifiedH1_iff_firstOrderMatrix_sub_one_sq_eq_zero hψ hw hM
    (Ne.isUnit h2) hτ hρτ c

omit [TopologicalSpace M] [IsTopologicalAddGroup M] [DiscreteTopology M]
  [ContinuousSMul (AbsoluteGaloisGroup K) M] in
/-- **The invariants of `ad⁰` at a protected place.** For `ρ` as in
`MonoidHom.IsProtectedAt.forall_adZeroRepresentation_apply_eq_self_iff` and `M ≅ ad⁰ ρ`, the group
`H⁰(K, M)` has `#k` elements when `q = #𝓀[K]` is `1` in `k`, and is trivial otherwise. -/
theorem natCard_H0_eq [DecidableEq k] :
    Nat.card (ContCohomology.H0 (AbsoluteGaloisGroup K) M) =
      if (Nat.card 𝓀[K] : k) = 1 then Nat.card k else 1 := by
  have hmem (m : M) : m ∈ ContCohomology.H0 (AbsoluteGaloisGroup K) M ↔
      ∀ σ, adZeroRepresentation ρ σ (ψ m) = ψ m := by
    rw [FixedPoints.mem_addSubgroup, (absoluteGaloisGroupRestrictEquiv K).surjective.forall]
    exact forall_congr' fun σ ↦ by rw [← hψ, ψ.injective.eq_iff]
  have hinv := h.forall_adZeroRepresentation_apply_eq_self_iff hc hp h2 hτ hρτ
  have htr (b : k) : !![0, b; 0, 0] ∈ LinearMap.ker (traceLinearMap (Fin 2) k k) := by
    simp [Matrix.trace_fin_two]
  let e : ContCohomology.H0 (AbsoluteGaloisGroup K) M ≃
      {b : k // (Nat.card 𝓀[K] : k) * b = b} :=
    { toFun m := ⟨(ψ m : Matrix (Fin 2) (Fin 2) k) 0 1, by
        obtain ⟨b, hb, hqb⟩ := (hinv _).1 ((hmem m).1 m.property)
        simpa [hb] using hqb⟩
      invFun b := ⟨ψ.symm ⟨_, htr b⟩, (hmem _).2 <| by
        rw [ψ.apply_symm_apply]
        exact (hinv _).2 ⟨b, rfl, b.property⟩⟩
      left_inv m := by
        obtain ⟨b, hb, -⟩ := (hinv _).1 ((hmem m).1 m.property)
        refine Subtype.ext (ψ.injective (Subtype.ext ?_))
        simp [hb]
      right_inv b := by simp }
  rw [Nat.card_congr e]
  split_ifs with hq
  · simp only [hq, one_mul]
    exact Nat.card_congr (Equiv.subtypeUnivEquiv fun _ ↦ trivial)
  · have hb (b : k) : (Nat.card 𝓀[K] : k) * b = b ↔ b = 0 := by
      rw [← sub_eq_zero, ← sub_one_mul, mul_eq_zero, sub_eq_zero]
      exact or_iff_right hq
    simp only [hb]
    exact Nat.card_unique

/-- **The size of the tangent line at a protected place.** For `ρ` as in
`MonoidHom.IsProtectedAt.forall_adZeroRepresentation_apply_eq_self_iff` over a finite field `k`
and `M ≅ ad⁰ ρ`, the unramified subgroup `L_v = H¹_ur(K, M)` has `#k` elements when
`q = #𝓀[K]` is `1` in `k`, and is trivial otherwise. -/
theorem natCard_unramifiedH1_eq [Finite k] [DecidableEq k] :
    Nat.card (unramifiedH1 K M) = if (Nat.card 𝓀[K] : k) = 1 then Nat.card k else 1 := by
  have : Finite M := Finite.of_equiv _ ψ.symm.toEquiv
  rw [natCard_unramifiedH1_eq_natCard_H0, h.natCard_H0_eq hc hp h2 hτ hρτ hψ]

/-- **The tangent line when `μ_p ⊂ K`.** For `ρ` as in
`MonoidHom.IsProtectedAt.forall_adZeroRepresentation_apply_eq_self_iff` over a finite field `k`
and `M ≅ ad⁰ ρ`, if `K` contains the `p`-th roots of unity then `L_v = H¹_ur(K, M)` has `#k`
elements. -/
theorem natCard_unramifiedH1_eq_natCard_of_hasEnoughRootsOfUnity [Finite k]
    [HasEnoughRootsOfUnity K p] : Nat.card (unramifiedH1 K M) = Nat.card k := by
  have hℓp : ¬ ringChar 𝓀[K] ∣ p := fun hd ↦
    (CharP.prime_ringChar 𝓀[K]).one_lt.ne' (hp.symm.eq_one_of_dvd hd)
  obtain ⟨j, hj⟩ := dvd_natCard_residueField_sub_one (IsLocalRing.isUnit_natCast_iff_not_dvd.2 hℓp)
  have hq : (Nat.card 𝓀[K] : k) = 1 := by
    rw [← Nat.sub_add_cancel Nat.card_pos, hj, Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero k p,
      zero_mul, zero_add, Nat.cast_one]
  classical
  rw [h.natCard_unramifiedH1_eq hc hp h2 hτ hρτ hψ]
  simp [hq]

/-- **The tangent line when Frobenius acts trivially.** For `ρ` as in
`MonoidHom.IsProtectedAt.forall_adZeroRepresentation_apply_eq_self_iff` over a finite field `k`
and `M ≅ ad⁰ ρ`, if some arithmetic Frobenius lift acts trivially then `q = #𝓀[K]` is `1` in `k`
and `L_v = H¹_ur(K, M)` has `#k` elements. -/
theorem natCard_unramifiedH1_eq_natCard_of_apply_eq_one [Finite k]
    {φ : Field.absoluteGaloisGroup K} (hφ : IsArithFrobeniusLift K φ) (hρφ : ρ φ = 1) :
    Nat.card (unramifiedH1 K M) = Nat.card k := by
  classical
  obtain ⟨-, hq⟩ := h.frobenius_entries hc hp (P := 1) (by rw [map_one]; exact hρτ) hφ
  simp only [map_one, hρφ, Units.val_one, one_apply_eq, div_one] at hq
  rw [h.natCard_unramifiedH1_eq hc hp h2 hτ hρτ hψ]
  simp [← hq]

end MonoidHom.IsProtectedAt
