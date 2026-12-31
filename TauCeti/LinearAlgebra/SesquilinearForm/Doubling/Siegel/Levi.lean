/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant
public import TauCeti.LinearAlgebra.SesquilinearForm.Doubling.Siegel.Parabolic
import TauCeti.LinearAlgebra.Determinant.Basic
import TauCeti.LinearAlgebra.Determinant.Semilinear

/-!
# Levi coordinates of the doubled hermitian space

The restriction to the diagonal and the multiplier together give a homomorphism
`LinearMap.siegelLeviProjection` on the Siegel parabolic of a doubled form. For a left-separating
form its kernel is exactly the unipotent radical.

For a signed hermitian space with perfect pairing, assume that `2` is invertible in the
coefficient algebra and the involution fixes the multipliers from `Sˣ`. Then these coordinates
identify both the Levi subgroup and the quotient by the unipotent radical with
`GL(V) × Sˣ`. The inverse on the Levi sends `(d, c)` to the block map with antidiagonal block
`c (d*)⁻¹` and diagonal block `d`. The multiplier is retained even when the module is zero.

Perfectness here means bijectivity of the map into the dual. It follows from
`TauCeti.SignedHermitianSpace.form_bijective` over a field and from
`TauCeti.SignedHermitianSpace.split_form_bijective` over the split quadratic algebra in finite
dimension. In the latter case the involution exchanges the two factors and fixes diagonal scalars.

The isometry `(x, y) ↦ (x, -y)` exchanges the two summands of the polarization. Conjugation
by it acts on the Levi coordinates by the involution `(d, c) ↦ (c (d*)⁻¹, c)`. Thus the
determinant argument for a character of the diagonal block becomes `c ^ n / σ (det d)`,
where `n` is the rank. This accounts for the multiplier in the Weyl action on Siegel induction.

## References

* E. Eischen, M. Harris, J.-S. Li and C. Skinner, *p-adic L-functions for unitary groups*,
  Forum Math. Pi 8 (2020), §4.1.1–4.1.2.
-/

public section

namespace TauCeti

variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]

/-- The Siegel Weyl representative exchanging the antidiagonal and diagonal of the double. -/
def siegelWeyl : (M × M) ≃ₗ[R] M × M :=
  (LinearEquiv.refl R M).prodCongr (LinearEquiv.neg R)

variable {R M}

@[simp]
theorem siegelWeyl_apply (v : M × M) : siegelWeyl R M v = (v.1, -v.2) := (rfl)

@[simp]
theorem siegelWeyl_inv : (siegelWeyl R M)⁻¹ = siegelWeyl R M := by
  rw [inv_eq_iff_mul_eq_one]
  ext v <;> simp [mul_apply_eq_comp]

/-- Conjugation by the Weyl representative swaps the two Levi blocks. -/
theorem siegelWeyl_mul_siegelLeviHom_mul_inv [Invertible (2 : R)] (a d : M ≃ₗ[R] M) :
    siegelWeyl R M * siegelLeviHom R M (a, d) * (siegelWeyl R M)⁻¹ =
      siegelLeviHom R M (d, a) := by
  apply LinearEquiv.toLinearMap_injective
  apply linearMap_ext_antidiag_diag <;> intro x <;> simp [mul_apply_eq_comp]

end TauCeti

open TauCeti

namespace LinearMap

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {I₁ I₂ : R →+* R} (B : M →ₛₗ[I₁] M →ₛₗ[I₂] N)
  (S : Type*) [Monoid S] [DistribMulAction S N]

omit [Monoid S] [DistribMulAction S N] in
/-- The Weyl representative preserves the doubled form. -/
theorem siegelWeyl_mem_isometryGroup_doubled : siegelWeyl R M ∈ B.doubled.isometryGroup :=
  mem_isometryGroup_iff.mpr fun x y ↦ by simp [doubled_apply]

/-- The pair `(Δ, ν)` of the action on the diagonal and the similitude multiplier. -/
def siegelLeviProjection : B.siegelParabolic S →* (M ≃ₗ[R] M) × Sˣ :=
  (B.siegelDiagHom S).prod ((MonoidHom.snd _ _).comp (B.siegelParabolic S).subtype)

theorem siegelLeviProjection_apply (p : B.siegelParabolic S) :
    B.siegelLeviProjection S p = (B.siegelDiagHom S p, p.val.2) := (rfl)

/-- The radical acts trivially on the diagonal and has multiplier one. -/
theorem siegelLeviProjection_eq_one_of_mem_siegelRadical (p : B.siegelParabolic S)
    (hp : p.val ∈ B.siegelRadical S) : B.siegelLeviProjection S p = 1 :=
  Prod.ext (B.siegelDiagHom_eq_one_of_mem_siegelRadical S p hp)
    (mem_siegelRadical_iff.mp hp).2.1

variable [Invertible (2 : R)]

/-- The two coordinates separate elements of the Levi subgroup. -/
theorem injective_siegelLeviProjection_inclusion (hB : B.SeparatingLeft) :
    Function.Injective ((B.siegelLeviProjection S).comp
      (Subgroup.inclusion (B.siegelLevi_le_siegelParabolic S))) := by
  intro m m' h
  simp only [MonoidHom.comp_apply, siegelLeviProjection_apply, Prod.mk.injEq] at h
  refine Subtype.ext (eq_of_mem_siegelLevi hB m.property m'.property (fun y ↦ ?_) h.2)
  let i := Subgroup.inclusion (B.siegelLevi_le_siegelParabolic S)
  exact (siegelDiagHom_apply_diag (i m) y).trans
    ((congrArg (fun d : M ≃ₗ[R] M ↦ (d y, d y)) h.1).trans
      (siegelDiagHom_apply_diag (i m') y).symm)

omit [Invertible (2 : R)] in
/-- For a left-separating form the unipotent radical is the kernel of `(Δ, ν)`. -/
theorem ker_siegelLeviProjection (hB : B.SeparatingLeft) :
    (B.siegelLeviProjection S).ker = (B.siegelRadical S).subgroupOf (B.siegelParabolic S) := by
  ext p
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
  refine ⟨fun hp ↦ ?_, B.siegelLeviProjection_eq_one_of_mem_siegelRadical S p⟩
  simp only [siegelLeviProjection_apply, Prod.ext_iff, Prod.fst_one, Prod.snd_one] at hp
  have hsim := (mem_siegelParabolic_iff.mp p.property).1
  have hdiag (y : M) : p.val.1 (y, y) = (y, y) := by
    simp [hp.1]
  refine mem_siegelRadical_iff.mpr ⟨hsim, hp.2, hdiag, fun v ↦ ?_⟩
  rw [mem_graph_iff, id_apply, eq_comm, ← sub_eq_zero]
  apply hB
  intro y
  have h := mem_similitudeGroup_iff.mp hsim v (y, y)
  rw [hdiag, hp.2, one_smul] at h
  rw [map_sub, LinearMap.sub_apply, ← doubled_apply B _ (y, y)]
  rw [map_sub, LinearMap.sub_apply, h, sub_self]

end LinearMap

namespace TauCeti.SignedHermitianSpace

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
  {σ : K →+* K} [RingHomInvPair σ σ] {ε : ℤˣ} (H : SignedHermitianSpace K V σ ε)
  (hH : Function.Bijective H.form)

/-- The determinant of the antidiagonal block is the multiplier to the power of the rank
times the conjugate inverse determinant of the diagonal block. -/
@[simp]
theorem det_siegelLeviAntidiag [Module.Free K V] [Module.Finite K V] (d : V ≃ₗ[K] V) (k : Kˣ) :
    LinearEquiv.det (H.siegelLeviAntidiag hH d k) =
      k ^ Module.finrank K V * (Units.map (σ : K →* K) (LinearEquiv.det d))⁻¹ := by
  have hd : LinearEquiv.det d.symm.dualMap = LinearEquiv.det d.symm :=
    Units.ext <| by
      rw [LinearEquiv.coe_det, LinearEquiv.coe_det, LinearEquiv.dualMap, LinearMap.det_dualMap]
  rw [siegelLeviAntidiag_def, map_mul, LinearEquiv.det_eq_pow_of_forall_eq_smul _ k
    (fun x ↦ LinearEquiv.smulOfUnit_apply k x)]
  let e := LinearEquiv.ofBijective H.form.flip.flip (by simpa only [LinearMap.flip_flip] using hH)
  rw [LinearMap.pairingContragredient_def]
  congr 1
  simpa only [LinearEquiv.symm_symm, LinearEquiv.contragredientHom_apply, hd,
    LinearEquiv.det_symm, map_inv] using
    LinearEquiv.det_conjₛₗ d.symm.dualMap e.symm

variable [Invertible (2 : K)] (S : Type*) [CommSemiring S] [Algebra S K]
  (hS : ∀ c : Sˣ, σ (algebraMap S K c) = algebraMap S K c)

/-- **Levi coordinates.** The action on the diagonal and the multiplier give an isomorphism
from the Siegel Levi subgroup to `GL(V) × Sˣ` when `2` is invertible in `K`, the form identifies
`V` with its dual, and the involution fixes the multipliers. -/
noncomputable def siegelLeviEquiv : H.form.siegelLevi S ≃* (V ≃ₗ[K] V) × Sˣ := by
  let f := (H.form.siegelLeviProjection S).comp
    (Subgroup.inclusion (H.form.siegelLevi_le_siegelParabolic S))
  let g : (V ≃ₗ[K] V) × Sˣ → H.form.siegelLevi S :=
    fun p ↦ ⟨_, H.siegelLeviAntidiag_mem_siegelLevi hH S p.1 p.2 (hS p.2)⟩
  have hr : Function.RightInverse g f := fun p ↦ Prod.ext (LinearEquiv.ext fun y ↦ by
    simp [f, g, LinearMap.siegelLeviProjection_apply, LinearMap.siegelDiagHom_apply]) rfl
  exact
    { toFun := f
      invFun := g
      right_inv := hr
      left_inv := hr.leftInverse_of_injective
        (H.form.injective_siegelLeviProjection_inclusion S H.separatingLeft)
      map_mul' := map_mul f }

/-- The forward isomorphism is the restriction of the parabolic projection. -/
theorem siegelLeviEquiv_apply (m : H.form.siegelLevi S) :
    H.siegelLeviEquiv hH S hS m = H.form.siegelLeviProjection S
      (Subgroup.inclusion (H.form.siegelLevi_le_siegelParabolic S) m) := (rfl)

/-- The inverse acts by `c (d*)⁻¹` on the antidiagonal and by `d` on the diagonal. -/
@[simp]
theorem coe_siegelLeviEquiv_symm_apply (p : (V ≃ₗ[K] V) × Sˣ) :
    ((H.siegelLeviEquiv hH S hS).symm p).val =
      (siegelLeviHom K V
        (H.siegelLeviAntidiag hH p.1 (Units.map (algebraMap S K : S →* K) p.2), p.1), p.2) := (rfl)

/-- The splitting of the projection to Levi coordinates, with image in the Siegel parabolic.
It allows a character of the parabolic to be evaluated directly on pairs `(d, c)`. -/
noncomputable def siegelLeviSection : (V ≃ₗ[K] V) × Sˣ →* H.form.siegelParabolic S :=
  (Subgroup.inclusion (H.form.siegelLevi_le_siegelParabolic S)).comp
    ((H.siegelLeviEquiv hH S hS).symm : _ →* _)

theorem siegelLeviSection_apply (p : (V ≃ₗ[K] V) × Sˣ) :
    H.siegelLeviSection hH S hS p = Subgroup.inclusion (H.form.siegelLevi_le_siegelParabolic S)
      ((H.siegelLeviEquiv hH S hS).symm p) := (rfl)

/-- The section picks out exactly the Levi subgroup inside the parabolic. -/
@[simp]
theorem range_siegelLeviSection :
    (H.siegelLeviSection hH S hS).range =
      (H.form.siegelLevi S).subgroupOf (H.form.siegelParabolic S) := by
  rw [siegelLeviSection, MonoidHom.range_comp,
    MulEquiv.range_eq_top, Subgroup.map_top, Subgroup.inclusion_range]

/-- The diagonal action and multiplier recover the coordinates of a Levi representative. -/
@[simp]
theorem siegelLeviProjection_siegelLeviSection (p : (V ≃ₗ[K] V) × Sˣ) :
    H.form.siegelLeviProjection S (H.siegelLeviSection hH S hS p) = p := by
  rw [siegelLeviSection_apply, ← siegelLeviEquiv_apply H hH S hS, MulEquiv.apply_symm_apply]

@[simp]
theorem siegelDiagHom_siegelLeviSection (p : (V ≃ₗ[K] V) × Sˣ) :
    H.form.siegelDiagHom S (H.siegelLeviSection hH S hS p) = p.1 :=
  congrArg Prod.fst (H.siegelLeviProjection_siegelLeviSection hH S hS p)

/-- The section acts by the scaled inverse adjoint on the antidiagonal and by `p.1` on the
diagonal. -/
@[simp]
theorem coe_siegelLeviSection_fst (p : (V ≃ₗ[K] V) × Sˣ) :
    (H.siegelLeviSection hH S hS p).val.1 = siegelLeviHom K V
      (H.siegelLeviAntidiag hH p.1 (Units.map (algebraMap S K : S →* K) p.2), p.1) := (rfl)

@[simp]
theorem coe_siegelLeviSection_snd (p : (V ≃ₗ[K] V) × Sˣ) :
    (H.siegelLeviSection hH S hS p).val.2 = p.2 := (rfl)

include hH hS in
/-- Every pair of coordinates occurs already on the Levi subgroup of the parabolic. -/
theorem surjective_siegelLeviProjection : Function.Surjective (H.form.siegelLeviProjection S) :=
  Function.RightInverse.surjective (H.siegelLeviProjection_siegelLeviSection hH S hS)

/-- The Levi quotient of the Siegel parabolic in diagonal and multiplier coordinates. -/
noncomputable def siegelParabolicQuotientEquiv :
    H.form.siegelParabolic S ⧸
      (H.form.siegelRadical S).subgroupOf (H.form.siegelParabolic S) ≃* (V ≃ₗ[K] V) × Sˣ :=
  QuotientGroup.liftEquiv _ (H.surjective_siegelLeviProjection hH S hS)
    (H.form.ker_siegelLeviProjection S H.separatingLeft).symm

@[simp]
theorem siegelParabolicQuotientEquiv_mk (p : H.form.siegelParabolic S) :
    H.siegelParabolicQuotientEquiv hH S hS (QuotientGroup.mk p) =
      H.form.siegelLeviProjection S p :=
  QuotientGroup.liftEquiv_mk _ _ _ _

/-- The inverse sends Levi coordinates to the class of their Levi representative. -/
@[simp low]
theorem siegelParabolicQuotientEquiv_symm_apply (p : (V ≃ₗ[K] V) × Sˣ) :
    (H.siegelParabolicQuotientEquiv hH S hS).symm p =
      QuotientGroup.mk (H.siegelLeviSection hH S hS p) := by
  rw [MulEquiv.symm_apply_eq, siegelParabolicQuotientEquiv_mk,
    siegelLeviProjection_siegelLeviSection]

/-- Replacing a parabolic element by its Levi representative preserves its radical coset. -/
@[simp]
theorem mk_siegelLeviSection_siegelLeviProjection (p : H.form.siegelParabolic S) :
    (QuotientGroup.mk (H.siegelLeviSection hH S hS (H.form.siegelLeviProjection S p)) :
      H.form.siegelParabolic S ⧸ (H.form.siegelRadical S).subgroupOf (H.form.siegelParabolic S)) =
      QuotientGroup.mk p := by
  apply (H.siegelParabolicQuotientEquiv hH S hS).injective
  simp

omit [Invertible (2 : K)] in
/-- For a multiplier from the base, exchanging the two Levi blocks twice recovers the
original diagonal block. -/
theorem siegelLeviAntidiag_involutive (c : Sˣ) (hc : σ (algebraMap S K c) = algebraMap S K c) :
    Function.Involutive fun d ↦
      H.siegelLeviAntidiag hH d (Units.map (algebraMap S K : S →* K) c) := by
  intro d
  have hmap : Units.map (σ : K →* K) (Units.map (algebraMap S K : S →* K) c) =
      Units.map (algebraMap S K : S →* K) c :=
    Units.ext hc
  simpa only [hmap] using H.siegelLeviAntidiag_siegelLeviAntidiag hH d
    (Units.map (algebraMap S K : S →* K) c)

omit [Invertible (2 : K)] in
/-- The involutive automorphism `(d, c) ↦ (c (d*)⁻¹, c)` of `GL(V) × Sˣ`.
When `2` is invertible this is conjugation by `siegelWeyl` in Levi coordinates, as shown in
`coe_siegelLeviEquiv_symm_siegelLeviWeyl`. -/
noncomputable def siegelLeviWeyl : MulAut ((V ≃ₗ[K] V) × Sˣ) where
  toEquiv := Equiv.prodCongrLeft fun c ↦
    (H.siegelLeviAntidiag_involutive hH S c (hS c)).toPerm _
  map_mul' p q := Prod.ext (by simp [siegelLeviAntidiag_mul]) rfl

omit [Invertible (2 : K)] in
/-- The Weyl action replaces the diagonal block by the antidiagonal block and fixes `c`. -/
theorem siegelLeviWeyl_apply (p : (V ≃ₗ[K] V) × Sˣ) :
    H.siegelLeviWeyl hH S hS p =
      (H.siegelLeviAntidiag hH p.1 (Units.map (algebraMap S K : S →* K) p.2), p.2) := (rfl)

omit [Invertible (2 : K)] in
@[simp]
theorem siegelLeviWeyl_symm : (H.siegelLeviWeyl hH S hS).symm = H.siegelLeviWeyl hH S hS :=
  (rfl)

omit [Invertible (2 : K)] in
@[simp]
theorem siegelLeviWeyl_apply_apply (p : (V ≃ₗ[K] V) × Sˣ) :
    H.siegelLeviWeyl hH S hS (H.siegelLeviWeyl hH S hS p) = p := by
  exact (H.siegelLeviWeyl hH S hS).symm_apply_apply p

/-- **Weyl conjugation in Levi coordinates.** In the original coordinates of the doubled
space the isometry `(x, y) ↦ (x, -y)` realizes the involution `(d, c) ↦ (c (d*)⁻¹, c)`. -/
theorem coe_siegelLeviEquiv_symm_siegelLeviWeyl (p : (V ≃ₗ[K] V) × Sˣ) :
    ((H.siegelLeviEquiv hH S hS).symm (H.siegelLeviWeyl hH S hS p)).val =
      MulAut.conj (siegelWeyl K V, (1 : Sˣ)) ((H.siegelLeviEquiv hH S hS).symm p).val := by
  simp only [coe_siegelLeviEquiv_symm_apply, siegelLeviWeyl_apply,
    MulAut.conj_apply, Prod.inv_mk, Prod.mk_mul_mk,
    siegelWeyl_mul_siegelLeviHom_mul_inv]
  exact Prod.ext (congrArg (fun a ↦ siegelLeviHom K V (a, _))
    (H.siegelLeviAntidiag_involutive hH S p.2 (hS p.2) p.1)) (by simp)

end TauCeti.SignedHermitianSpace
