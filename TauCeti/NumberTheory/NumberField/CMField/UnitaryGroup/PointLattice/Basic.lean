/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Lattice.Full
public import TauCeti.LinearAlgebra.SesquilinearForm.Dual.Submodule
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.MulIndicator
import TauCeti.Algebra.Module.Lattice
import TauCeti.LinearAlgebra.Matrix.FormAdjoint
import TauCeti.NumberTheory.NumberField.Global.Adeles.Denominator
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# Lattices of finite adelic points

For a hermitian space with adelic frame `V = (J, x)` and a finite unitary point `g`,
`V.finiteLattice g` is the integral adelic module `(x_f g) Ôⁿ`, in rational coordinates.
The form `V.finiteForm y z = y* J z` makes this module self-dual: integrality of the
pairings with its vectors characterizes membership. Moreover, inclusion of two such modules
is equivalent to equality, and to membership of the relative point in the standard integral
unitary subgroup. Thus the lattices are indexed exactly by the left cosets `g K₀` of the
standard integral unitary subgroup. Each lattice is compact, and a rational isometry
`γ ∈ U(J)(E⁺)` carries the lattice of `g` onto the lattice of `x_f⁻¹ γ x_f g`, the point moved by
the finite component of the rational embedding of `γ`.

These are modules over the integral finite adeles, rather than the modules of rational
integral vectors `V.lattice`. The latter are recovered by intersecting with the rational
vectors. The finite point lattices are self-dual (`dualSubmodule_finiteLattice`). No condition on
roots of unity, grading, or unramifiedness is needed here. The diagonal image of `V.lattice` is
dense in the finite point lattice at the identity (`closure_image_lattice`), so self-duality
descends to `V.lattice` (`gramDual_lattice`).

Every linear map between finite adelic realizations has an adjoint for the finite forms
(`exists_isAdjointPair_finiteForm`); the proof uses the form adjoint of its matrix.

For every choice of signs, `V.lattice` lies between `m 𝓞_Eⁿ` and `m⁻¹ 𝓞_Eⁿ` for some positive
integer `m`, so it is a full `ℤ`-lattice in `E^n` (`instIsFullLatticeLattice`).

## References

* O. T. O'Meara, *Introduction to Quadratic Forms*, §82, for self-dual lattices.

The statements correspond to `New.Space.mem_lattice_iff_formFin`, `New.Space.lattice_le_iff`
and `New.Space.lattice_eq_iff` in `src/Lib/Weil/Periods/PointLattice.lean` of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0). The proofs here use the existing adelic
frame and integral subgroup APIs; no code from that project is copied.
-/

public noncomputable section

open IsDedekindDomain Matrix Module NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → ℤˣ}
  (V : FramedHermitianSpace E s)

/-- The integral adelic module `(x_f g) Ôⁿ` of a finite unitary point, in rational coordinates. -/
def finiteLattice (g : finiteAdelicUnitaryGroup E ι) :
    Submodule (FiniteAdeleRing.integralAdeles (𝓞 E) E) (ι → 𝔸ᶠ[E]) :=
  (Submodule.pi Set.univ fun _ : ι ↦
    (1 : Submodule (FiniteAdeleRing.integralAdeles (𝓞 E) E) 𝔸ᶠ[E])).comap
      (((↑(V.frame.2 * g)⁻¹ : Matrix ι ι 𝔸ᶠ[E]).mulVecLin).restrictScalars _)

/-- Membership is integrality of every coordinate in the moved frame. -/
@[simp]
theorem mem_finiteLattice_iff (g : finiteAdelicUnitaryGroup E ι) (z : ι → 𝔸ᶠ[E]) :
    z ∈ V.finiteLattice g ↔ ∀ i,
      ((↑(V.frame.2 * g)⁻¹ : Matrix ι ι 𝔸ᶠ[E]) *ᵥ z) i ∈
        FiniteAdeleRing.integralAdeles (𝓞 E) E := by
  simp [finiteLattice, Submodule.mem_pi, Submodule.mem_one, Subalgebra.algebraMap_eq]

/-- The finite hermitian pairing `y* J z` in rational coordinates: the sesquilinear form of the
Gram matrix, conjugate-linear in the first vector. -/
def finiteForm : (ι → 𝔸ᶠ[E]) →ₗ⋆[𝔸ᶠ[E]] (ι → 𝔸ᶠ[E]) →ₗ[𝔸ᶠ[E]] 𝔸ᶠ[E] :=
  Matrix.toLinearMapₛₗ₂' 𝔸ᶠ[E] (starRingEnd 𝔸ᶠ[E]) (RingHom.id 𝔸ᶠ[E])
    (V.gram.map (algebraMap E 𝔸ᶠ[E]))

/-- The defining formula for the finite pairing. -/
theorem finiteForm_def (y z : ι → 𝔸ᶠ[E]) :
    V.finiteForm y z = star y ⬝ᵥ (V.gram.map (algebraMap E 𝔸ᶠ[E]) *ᵥ z) := by
  simp only [finiteForm, Matrix.toLinearMapₛₗ₂'_apply, dotProduct, mulVec, Finset.mul_sum,
    starRingEnd_apply, RingHom.id_apply, smul_eq_mul, Pi.star_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Swapping the vectors conjugates the finite pairing. -/
@[simp]
theorem star_finiteForm (y z : ι → 𝔸ᶠ[E]) :
    star (V.finiteForm y z) = V.finiteForm z y := by
  rw [finiteForm_def, finiteForm_def]
  exact (V.isHermitian_gram.map (algebraMap E 𝔸ᶠ[E])
    (fun a ↦ algebraMap_star_comm a)).star_dotProduct_mulVec_comm y z

/-- Every linear map between the finite adelic realizations of two framed spaces has an adjoint
for their finite forms (in the proof, the form adjoint `J⁻¹ * Tᴴ * J'` of its matrix `T`).
`IsAdjointPair` is applied to the flipped forms, so that their first variable is linear. -/
theorem exists_isAdjointPair_finiteForm {κ : Type*} [Fintype κ] [DecidableEq κ] {t : κ → ℤˣ}
    (V' : FramedHermitianSpace E t) (f : (ι → 𝔸ᶠ[E]) →ₗ[𝔸ᶠ[E]] (κ → 𝔸ᶠ[E])) :
    ∃ g : (κ → 𝔸ᶠ[E]) →ₗ[𝔸ᶠ[E]] (ι → 𝔸ᶠ[E]),
      V.finiteForm.flip.IsAdjointPair V'.finiteForm.flip f g := by
  have hJ : IsUnit (V.gram.map (algebraMap E 𝔸ᶠ[E])).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (V.isUnit_gram.map (algebraMap E 𝔸ᶠ[E]).mapMatrix)
  refine ⟨(formAdjoint (V.gram.map (algebraMap E 𝔸ᶠ[E])) (V'.gram.map (algebraMap E 𝔸ᶠ[E]))
    f.toMatrix').mulVecLin, fun x y ↦ star_injective ?_⟩
  -- After conjugating, both sides are the two sides of the form-adjoint identity.
  simp only [LinearMap.flip_apply, V.star_finiteForm, V'.star_finiteForm]
  simp only [finiteForm_def, Matrix.mulVecLin_apply]
  rw [← f.toMatrix'_mulVec x]
  exact (dotProduct_mulVec_formAdjoint hJ x y).symm

/-- On rational vectors the finite-adelic pairing is the diagonal image of the rational
Hermitian pairing. -/
@[simp] theorem finiteForm_algebraMap (y z : ι → E) :
    V.finiteForm (algebraMap E 𝔸ᶠ[E] ∘ y) (algebraMap E 𝔸ᶠ[E] ∘ z) =
      algebraMap E 𝔸ᶠ[E] (star y ⬝ᵥ (V.gram *ᵥ z)) := by
  rw [V.finiteForm_def, RingHom.map_dotProduct]
  have hstar : algebraMap E 𝔸ᶠ[E] ∘ star y = star (algebraMap E 𝔸ᶠ[E] ∘ y) :=
    funext fun i ↦ algebraMap_star_comm (y i)
  have hmul : algebraMap E 𝔸ᶠ[E] ∘ (V.gram *ᵥ z) =
      V.gram.map (algebraMap E 𝔸ᶠ[E]) *ᵥ (algebraMap E 𝔸ᶠ[E] ∘ z) :=
    funext fun i ↦ (algebraMap E 𝔸ᶠ[E]).map_mulVec V.gram z i
  rw [hstar, hmul]

/-- The finite-adelic pairing with a fixed first vector is continuous. -/
theorem continuous_finiteForm (y : ι → 𝔸ᶠ[E]) : Continuous (V.finiteForm y) := by
  exact (continuous_const.dotProduct (continuous_const.matrix_mulVec continuous_id)).congr
    (fun z ↦ (V.finiteForm_def y z).symm)

/-- Coordinates in the moved finite frame invert the moved frame. -/
private theorem inv_mulVec_frame_mulVec (g : finiteAdelicUnitaryGroup E ι) (y : ι → 𝔸ᶠ[E]) :
    (↑(V.frame.2 * g)⁻¹ : Matrix ι ι 𝔸ᶠ[E]) *ᵥ ((↑(V.frame.2 * g) : Matrix ι ι 𝔸ᶠ[E]) *ᵥ y) =
      y := by
  rw [mulVec_mulVec, Units.inv_mul, one_mulVec]

/-- The moved finite frame inverts its coordinates. -/
private theorem frame_mulVec_inv_mulVec (g : finiteAdelicUnitaryGroup E ι) (y : ι → 𝔸ᶠ[E]) :
    (↑(V.frame.2 * g) : Matrix ι ι 𝔸ᶠ[E]) *ᵥ ((↑(V.frame.2 * g)⁻¹ : Matrix ι ι 𝔸ᶠ[E]) *ᵥ y) =
      y := by
  rw [mulVec_mulVec, Units.mul_inv, one_mulVec]

/-- In the moved finite frame the pairing is the standard hermitian dot product. -/
theorem finiteForm_mulVec (g : finiteAdelicUnitaryGroup E ι) (y z : ι → 𝔸ᶠ[E]) :
    V.finiteForm ((↑(V.frame.2 * g) : Matrix ι ι 𝔸ᶠ[E]) *ᵥ y)
      ((↑(V.frame.2 * g) : Matrix ι ι 𝔸ᶠ[E]) *ᵥ z) = star y ⬝ᵥ z := by
  rw [finiteForm_def, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec,
    mulVec_mulVec, ← star_eq_conjTranspose, V.star_mul_gram_mul_finiteFrame g, one_mulVec]

/-- The finite pairing represents every linear functional on the finite adelic space. -/
theorem finiteForm_surjective : Function.Surjective V.finiteForm := by
  intro l
  -- Use the frame moved by the identity so that `finiteForm_mulVec` applies directly.
  let g := V.frame.2 * (1 : finiteAdelicUnitaryGroup E ι)
  let e := Matrix.toLin'OfInv (Units.inv_mul g) (Units.mul_inv g)
  have he (v : ι → 𝔸ᶠ[E]) : e v = (g : Matrix ι ι 𝔸ᶠ[E]) *ᵥ v := rfl
  let v (j : ι) := star (l (e (Pi.single j 1)))
  refine ⟨e v, ((Pi.basisFun 𝔸ᶠ[E] ι).map e).ext fun j ↦ ?_⟩
  simp only [Basis.map_apply, Pi.basisFun_apply]
  rw [he v, he (Pi.single j 1), V.finiteForm_mulVec 1]
  simp [v, dotProduct_single, he]

/-- Pairings may be computed from the coordinates of both vectors in any moved finite frame. -/
theorem finiteForm_eq_dotProduct (g : finiteAdelicUnitaryGroup E ι) (y z : ι → 𝔸ᶠ[E]) :
    V.finiteForm y z =
      star ((↑(V.frame.2 * g)⁻¹ : Matrix ι ι 𝔸ᶠ[E]) *ᵥ y) ⬝ᵥ
        ((↑(V.frame.2 * g)⁻¹ : Matrix ι ι 𝔸ᶠ[E]) *ᵥ z) := by
  rw [← V.finiteForm_mulVec g, V.frame_mulVec_inv_mulVec, V.frame_mulVec_inv_mulVec]

/-- Multiplication by the moved finite frame identifies integral vectors with its lattice. -/
theorem mulVec_mem_finiteLattice_iff (g : finiteAdelicUnitaryGroup E ι) (y : ι → 𝔸ᶠ[E]) :
    (↑(V.frame.2 * g) : Matrix ι ι 𝔸ᶠ[E]) *ᵥ y ∈ V.finiteLattice g ↔
      ∀ i, y i ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E := by
  rw [V.mem_finiteLattice_iff, V.inv_mulVec_frame_mulVec]

/-- Each column `x_f g eᵢ` of the moved frame is a vector of its finite lattice. -/
theorem mulVec_single_one_mem_finiteLattice (g : finiteAdelicUnitaryGroup E ι) (i : ι) :
    (↑(V.frame.2 * g) : Matrix ι ι 𝔸ᶠ[E]) *ᵥ Pi.single i 1 ∈ V.finiteLattice g := by
  rw [V.mulVec_mem_finiteLattice_iff]
  intro j
  by_cases hij : i = j <;> simp [hij]

/-- The restriction of a matrix action to `S` preserves the point lattice exactly when the
matrix in the moved finite frame has integral entries at every place in `S`. -/
theorem indicatorOne_smul_mulVec_mem_finiteLattice_iff (g : finiteAdelicUnitaryGroup E ι)
    (S : Set (HeightOneSpectrum (𝓞 E))) (P : Matrix ι ι 𝔸ᶠ[E]) :
    (∀ y ∈ V.finiteLattice g,
      FiniteAdeleRing.indicatorOne (K := E) S • (P *ᵥ y) ∈ V.finiteLattice g) ↔
    ∀ v ∈ S, ∀ i j, ((↑(V.frame.2 * g)⁻¹ : Matrix ι ι 𝔸ᶠ[E]) * P *
      (↑(V.frame.2 * g) : Matrix ι ι 𝔸ᶠ[E])) i j v ∈ v.adicCompletionIntegers E := by
  let F : GL ι 𝔸ᶠ[E] := V.frame.2 * g
  let M := (↑F⁻¹ : Matrix ι ι 𝔸ᶠ[E]) * P * (F : Matrix ι ι 𝔸ᶠ[E])
  have hcoords (z : ι → 𝔸ᶠ[E]) :
      (↑F⁻¹ : Matrix ι ι 𝔸ᶠ[E]) *ᵥ
        (FiniteAdeleRing.indicatorOne (K := E) S • (P *ᵥ ((F : Matrix ι ι 𝔸ᶠ[E]) *ᵥ z))) =
        FiniteAdeleRing.indicatorOne (K := E) S • (M *ᵥ z) := by
    simp only [mulVec_smul, mulVec_mulVec, M, Matrix.mul_assoc]
  constructor
  · intro h v hv i j
    have hcol := (V.mem_finiteLattice_iff g _).1
      (h _ (V.mulVec_single_one_mem_finiteLattice g j)) i
    rw [hcoords, mulVec_single_one, Pi.smul_apply, smul_eq_mul] at hcol
    exact (FiniteAdeleRing.indicatorOne_mul_mem_integralAdeles_iff S _).1 hcol v hv
  · intro h y hy
    let z := (↑F⁻¹ : Matrix ι ι 𝔸ᶠ[E]) *ᵥ y
    rw [← V.frame_mulVec_inv_mulVec g y, V.mem_finiteLattice_iff]
    intro i
    rw [hcoords, Pi.smul_apply, smul_eq_mul,
      FiniteAdeleRing.indicatorOne_mul_mem_integralAdeles_iff]
    intro v hv
    have heval : (M *ᵥ z) i v = ∑ j, M i j v * z j v := by
      simpa only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, ContinuousAlgHom.coe_coe,
        FiniteAdeleRing.proj_apply, Function.comp_apply, mulVec, dotProduct] using
        (FiniteAdeleRing.proj E v).toAlgHom.toRingHom.map_dotProduct (M i) z
    rw [heval]
    exact sum_mem fun j _ ↦ mul_mem (h v hv i j)
      (FiniteAdeleRing.mem_integralAdeles.1 ((V.mem_finiteLattice_iff g _).1 hy j) v)

/-- On any set of places, a matrix preserves the point lattice if and only if its complement
`1 - P` does. Neither matrix needs to be a projection. -/
theorem indicatorOne_smul_one_sub_mulVec_mem_finiteLattice_iff (g : finiteAdelicUnitaryGroup E ι)
    (S : Set (HeightOneSpectrum (𝓞 E))) (P : Matrix ι ι 𝔸ᶠ[E]) :
    (∀ y ∈ V.finiteLattice g,
      FiniteAdeleRing.indicatorOne (K := E) S • ((1 - P) *ᵥ y) ∈ V.finiteLattice g) ↔
    (∀ y ∈ V.finiteLattice g,
      FiniteAdeleRing.indicatorOne (K := E) S • (P *ᵥ y) ∈ V.finiteLattice g) := by
  refine forall_congr' fun y ↦ forall_congr' fun hy ↦ ?_
  let e : FiniteAdeleRing.integralAdeles (𝓞 E) E :=
    ⟨_, FiniteAdeleRing.indicatorOne_mem_integralAdeles S⟩
  simpa only [Subalgebra.smul_def, sub_mulVec, one_mulVec, smul_sub, e] using
    (V.finiteLattice g).sub_mem_iff_right ((V.finiteLattice g).smul_mem e hy)

/-- Pairings of two vectors of the same finite lattice are integral. -/
theorem finiteForm_mem_integralAdeles (g : finiteAdelicUnitaryGroup E ι)
    {y z : ι → 𝔸ᶠ[E]} (hy : y ∈ V.finiteLattice g) (hz : z ∈ V.finiteLattice g) :
    V.finiteForm y z ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E := by
  rw [V.finiteForm_eq_dotProduct g]
  exact Subalgebra.sum_mem _ fun i _ ↦ Subalgebra.mul_mem _
    (star_mem_integralAdeles_iff.2 ((V.mem_finiteLattice_iff g y).1 hy i))
    ((V.mem_finiteLattice_iff g z).1 hz i)

/-- Self-duality: integral pairings against the lattice characterize its vectors. -/
theorem mem_finiteLattice_iff_finiteForm (g : finiteAdelicUnitaryGroup E ι) (z : ι → 𝔸ᶠ[E]) :
    z ∈ V.finiteLattice g ↔ ∀ y ∈ V.finiteLattice g,
      V.finiteForm y z ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E := by
  refine ⟨fun hz y hy ↦ V.finiteForm_mem_integralAdeles g hy hz, fun h ↦ ?_⟩
  rw [V.mem_finiteLattice_iff]
  intro i
  have h' := h _ (V.mulVec_single_one_mem_finiteLattice g i)
  rw [V.finiteForm_eq_dotProduct g, V.inv_mulVec_frame_mulVec] at h'
  simpa only [Pi.star_single, star_one, single_dotProduct, one_mul] using h'

/-- A finite adelic point lattice is its own dual for the finite pairing. -/
@[simp]
theorem dualSubmodule_finiteLattice (g : finiteAdelicUnitaryGroup E ι) :
    V.finiteForm.dualSubmodule star_algebraMap_integralAdeles_mem_one (V.finiteLattice g) =
      V.finiteLattice g := by
  have hB (x y : ι → 𝔸ᶠ[E]) : V.finiteForm y x = (1 : ℤˣ) • star (V.finiteForm x y) := by
    rw [one_smul, V.star_finiteForm]
  ext z
  rw [LinearMap.mem_dualSubmodule_iff_flip (σ := starRingEnd 𝔸ᶠ[E]) hB,
    V.mem_finiteLattice_iff_finiteForm g z]
  simp only [Submodule.mem_one, ← Set.mem_range, Subalgebra.setRange_algebraMap, SetLike.mem_coe]

/-- Inclusion of point lattices is membership of the relative point in the integral subgroup. -/
theorem finiteLattice_le_iff (g h : finiteAdelicUnitaryGroup E ι) :
    V.finiteLattice h ≤ V.finiteLattice g ↔
      g⁻¹ * h ∈ integralAdelicUnitaryGroup E ι := by
  have hcoords (y : ι → 𝔸ᶠ[E]) :
      (↑(V.frame.2 * g)⁻¹ : Matrix ι ι 𝔸ᶠ[E]) *ᵥ
        ((↑(V.frame.2 * h) : Matrix ι ι 𝔸ᶠ[E]) *ᵥ y) =
          (↑((g⁻¹ * h : finiteAdelicUnitaryGroup E ι) : GL ι 𝔸ᶠ[E]) :
            Matrix ι ι 𝔸ᶠ[E]) *ᵥ y := by
    simp only [mulVec_mulVec, ← Units.val_mul, _root_.mul_inv_rev,
      mul_assoc, inv_mul_cancel_left, Subgroup.coe_mul, Subgroup.coe_inv]
  refine ⟨fun hle ↦ mem_integralAdelicUnitaryGroup_iff.2 fun i j ↦ ?_, fun hint y hy ↦ ?_⟩
  · have := (V.mem_finiteLattice_iff g _).1 (hle (V.mulVec_single_one_mem_finiteLattice h j)) i
    rwa [hcoords, mulVec_single_one] at this
  · rw [V.mem_finiteLattice_iff] at hy ⊢
    rw [← V.frame_mulVec_inv_mulVec h y, hcoords]
    exact (FiniteAdeleRing.forall_mulVec_mem_integralAdeles_iff
      (mem_integralAdelicUnitaryGroup_iff_mem_range_integralGL.1 hint)).2 hy

/-- Two self-dual point lattices cannot be strictly included in one another. -/
theorem finiteLattice_eq_of_le {g h : finiteAdelicUnitaryGroup E ι}
    (hgh : V.finiteLattice h ≤ V.finiteLattice g) : V.finiteLattice h = V.finiteLattice g := by
  apply le_antisymm hgh
  rw [V.finiteLattice_le_iff] at hgh ⊢
  simpa using (integralAdelicUnitaryGroup E ι).inv_mem hgh

/-- Equality of lattices is equality of the left cosets `g K₀ = h K₀` of the standard integral
subgroup. -/
theorem finiteLattice_eq_iff (g h : finiteAdelicUnitaryGroup E ι) :
    V.finiteLattice g = V.finiteLattice h ↔ g⁻¹ * h ∈ integralAdelicUnitaryGroup E ι := by
  rw [← V.finiteLattice_le_iff]
  exact ⟨fun h ↦ h.ge, fun h ↦ (V.finiteLattice_eq_of_le h).symm⟩

/-- Right multiplication by an integral unitary point leaves the lattice unchanged. -/
theorem finiteLattice_mul_of_mem_integralAdelicUnitaryGroup (g k : finiteAdelicUnitaryGroup E ι)
    (hk : k ∈ integralAdelicUnitaryGroup E ι) : V.finiteLattice (g * k) = V.finiteLattice g := by
  symm
  simpa [V.finiteLattice_eq_iff] using hk

/-- Rational points in the finite lattice at the identity are the integral rational lattice. -/
theorem mem_finiteLattice_one_iff (y : ι → E) :
    (algebraMap E 𝔸ᶠ[E] ∘ y) ∈ V.finiteLattice 1 ↔ y ∈ V.lattice := by
  simp only [mem_finiteLattice_iff, mem_lattice_iff, OneMemClass.coe_one, mul_one]

/-- The hermitian pairing of two vectors in the lattice of a framed hermitian space is an
algebraic integer. -/
theorem isIntegral_star_dotProduct_gram_mulVec {y y' : ι → E} (hy : y ∈ V.lattice)
    (hy' : y' ∈ V.lattice) : IsIntegral ℤ (star y' ⬝ᵥ V.gram *ᵥ y) := by
  have h := V.finiteForm_mem_integralAdeles 1
    ((V.mem_finiteLattice_one_iff y').2 hy') ((V.mem_finiteLattice_one_iff y).2 hy)
  rw [finiteForm_algebraMap, FiniteAdeleRing.algebraMap_mem_integralAdeles_iff] at h
  obtain ⟨a, ha⟩ := h
  exact ha ▸ a.isIntegral_coe

/-- **The point lattices are compact**: the lattice of `g` is the image of the compact set `Ôⁿ`
under the moved frame `x_f g`. -/
theorem isCompact_finiteLattice (g : finiteAdelicUnitaryGroup E ι) :
    IsCompact (V.finiteLattice g : Set (ι → 𝔸ᶠ[E])) := by
  have hO : IsCompact (Set.univ.pi fun _ : ι ↦
      (FiniteAdeleRing.integralAdeles (𝓞 E) E : Set 𝔸ᶠ[E])) :=
    isCompact_univ_pi fun _ ↦ FiniteAdeleRing.isCompact_integralAdeles
  have himage : (V.finiteLattice g : Set (ι → 𝔸ᶠ[E])) =
      (fun v ↦ (↑(V.frame.2 * g) : Matrix ι ι 𝔸ᶠ[E]) *ᵥ v) '' Set.univ.pi fun _ ↦
        (FiniteAdeleRing.integralAdeles (𝓞 E) E : Set 𝔸ᶠ[E]) := by
    ext z
    refine ⟨fun hz ↦ ⟨_, fun i _ ↦ (V.mem_finiteLattice_iff g z).1 hz i,
      V.frame_mulVec_inv_mulVec g z⟩, ?_⟩
    rintro ⟨v, hv, rfl⟩
    exact (V.mulVec_mem_finiteLattice_iff g v).2 fun i ↦ hv i (Set.mem_univ i)
  rw [himage]
  exact hO.image (continuous_const.matrix_mulVec continuous_id)

/-- The lattice of a finite unitary point is open in the space of finite-adelic vectors. -/
theorem isOpen_finiteLattice (g : finiteAdelicUnitaryGroup E ι) :
    IsOpen (V.finiteLattice g : Set (ι → 𝔸ᶠ[E])) := by
  have hpre : (V.finiteLattice g : Set (ι → 𝔸ᶠ[E])) =
      (fun z ↦ (↑(V.frame.2 * g)⁻¹ : Matrix ι ι 𝔸ᶠ[E]) *ᵥ z) ⁻¹'
        (Set.univ.pi fun _ : ι ↦ (FiniteAdeleRing.integralAdeles (𝓞 E) E : Set 𝔸ᶠ[E])) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_univ_pi, SetLike.mem_coe, V.mem_finiteLattice_iff]
  rw [hpre]
  exact (isOpen_set_pi Set.finite_univ fun _ _ ↦
    FiniteAdeleRing.isOpen_integralAdeles (𝓞 E) E).preimage
      (continuous_const.matrix_mulVec continuous_id)

/-- The diagonal image of the rational lattice is dense in the finite point lattice at the
identity. -/
theorem closure_image_lattice :
    closure ((fun x : ι → E ↦ algebraMap E 𝔸ᶠ[E] ∘ x) '' (V.lattice : Set (ι → E))) =
      (V.finiteLattice 1 : Set (ι → 𝔸ᶠ[E])) := by
  let e : (ι → E) → (ι → 𝔸ᶠ[E]) := fun x ↦ algebraMap E 𝔸ᶠ[E] ∘ x
  have he : DenseRange e := DenseRange.piMap fun _ ↦
    FiniteAdeleRing.denseRange_algebraMap (R := 𝓞 E) (K := E)
  have hpre : e ⁻¹' (V.finiteLattice 1 : Set (ι → 𝔸ᶠ[E])) = V.lattice :=
    Set.ext (V.mem_finiteLattice_one_iff)
  rw [← hpre]
  exact subset_antisymm
    (closure_minimal (Set.image_preimage_subset _ _) (V.isCompact_finiteLattice 1).isClosed)
    (he.subset_closure_image_preimage_of_isOpen (V.isOpen_finiteLattice 1))

/-- The rational lattice of an adelic frame is its own Hermitian dual. -/
@[simp]
theorem gramDual_lattice : V.gramDual V.lattice = V.lattice := by
  refine le_antisymm ?_ ?_
  · intro x hx
    let e (y : ι → E) : ι → 𝔸ᶠ[E] := algebraMap E 𝔸ᶠ[E] ∘ y
    let O := FiniteAdeleRing.integralAdeles (𝓞 E) E
    have hclosed : IsClosed (V.finiteForm (e x) ⁻¹' (O : Set 𝔸ᶠ[E])) :=
      (FiniteAdeleRing.isClosed_integralAdeles (R := 𝓞 E) (K := E)).preimage
        (V.continuous_finiteForm (e x))
    have hsub : e '' (V.lattice : Set (ι → E)) ⊆ V.finiteForm (e x) ⁻¹' (O : Set 𝔸ᶠ[E]) := by
      rintro _ ⟨y, hy, rfl⟩
      simp only [Set.mem_preimage, SetLike.mem_coe, e, O, V.finiteForm_algebraMap,
        ← V.gramForm_apply, FiniteAdeleRing.algebraMap_mem_integralAdeles_iff]
      exact (V.mem_gramDual_iff _ _).mp hx y hy
    refine (V.mem_finiteLattice_one_iff _).mp <|
      (V.mem_finiteLattice_iff_finiteForm 1 (e x)).mpr fun z hz ↦ ?_
    rw [← V.star_finiteForm, star_mem_integralAdeles_iff]
    exact closure_minimal hsub hclosed (V.closure_image_lattice.symm ▸ hz)
  · intro x hx
    rw [V.mem_gramDual_iff]
    intro y hy
    rw [V.gramForm_apply, RingHom.mem_range, ← IsIntegralClosure.isIntegral_iff (A := 𝓞 E) (R := ℤ)]
    exact V.isIntegral_star_dotProduct_gram_mulVec hy hx

/-- **Rational isometries move the point lattices.** For `γ ∈ U(J)(E⁺)`, read diagonally over
`𝔸_f`, multiplication by `γ` carries the lattice of `g` onto the lattice of `x_f⁻¹ γ x_f g`, the
product of the finite component of the rational embedding of `γ` with `g`. -/
theorem mulVec_mem_finiteLattice_rationalEmbedding_mul_iff (γ : unitaryGroupOf V.gram)
    (g : finiteAdelicUnitaryGroup E ι) (z : ι → 𝔸ᶠ[E]) :
    (↑(GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) (γ : GL ι E)) : Matrix ι ι 𝔸ᶠ[E]) *ᵥ z ∈
        V.finiteLattice (adelicUnitaryGroup.finitePart E s (V.rationalEmbedding γ) * g) ↔
      z ∈ V.finiteLattice g := by
  -- The moved frame is `x_f (x_f⁻¹ γ x_f g) = γ (x_f g)`.
  have hframe : V.frame.2 * ((adelicUnitaryGroup.finitePart E s (V.rationalEmbedding γ) * g :
      finiteAdelicUnitaryGroup E ι) : GL ι 𝔸ᶠ[E]) =
        GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) (γ : GL ι E) * (V.frame.2 * g) := by
    simp only [Subgroup.coe_mul, adelicUnitaryGroup.coe_finitePart, coe_rationalEmbedding,
      ← mul_assoc, mul_inv_cancel, one_mul]
  have hγ : (↑(GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) (γ : GL ι E))⁻¹ :
      Matrix ι ι 𝔸ᶠ[E]) *ᵥ ((↑(GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) (γ : GL ι E)) :
        Matrix ι ι 𝔸ᶠ[E]) *ᵥ z) = z := by
    rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
  rw [V.mem_finiteLattice_iff, V.mem_finiteLattice_iff, hframe, _root_.mul_inv_rev,
    Units.val_mul, ← mulVec_mulVec, hγ]

/-! ### The lattice is a full lattice -/

/-- **The lattice of a space lies between `m 𝓞_Eⁿ` and `m⁻¹ 𝓞_Eⁿ`** for some positive integer
`m`: multiplication by `m` carries the vectors with coordinates in `𝓞_E` into `Λ_V`, and `Λ_V`
into the vectors with coordinates in `𝓞_E`. -/
theorem exists_nsmul_mem_lattice_and_nsmul_mem_range :
    ∃ m : ℕ, m ≠ 0 ∧
      (∀ y : ι → E, (∀ i, y i ∈ (algebraMap (𝓞 E) E).range) → m • y ∈ V.lattice) ∧
      ∀ y ∈ V.lattice, ∀ i, (m • y) i ∈ (algebraMap (𝓞 E) E).range := by
  let O := FiniteAdeleRing.integralAdeles (𝓞 E) E
  obtain ⟨m, hm, hma⟩ := NumberField.FiniteAdeleRing.exists_natCast_mul_forall_mem_integralAdeles
    (Sum.elim (fun p : ι × ι ↦ (V.frame.2 : Matrix ι ι 𝔸ᶠ[E]) p.1 p.2)
      fun p : ι × ι ↦ (↑V.frame.2⁻¹ : Matrix ι ι 𝔸ᶠ[E]) p.1 p.2)
  have hcomp (y : ι → E) :
      algebraMap E 𝔸ᶠ[E] ∘ (m • y) = (m : 𝔸ᶠ[E]) • (algebraMap E 𝔸ᶠ[E] ∘ y) := by
    ext i
    simp [nsmul_eq_mul]
  -- If `m A` and `z` are integral, so is `A (m z)`.
  have hmul (A : Matrix ι ι 𝔸ᶠ[E]) (hA : ∀ i j, (m : 𝔸ᶠ[E]) * A i j ∈ O) (z : ι → 𝔸ᶠ[E])
      (hz : ∀ j, z j ∈ O) (i : ι) : (A *ᵥ ((m : 𝔸ᶠ[E]) • z)) i ∈ O := by
    rw [mulVec_smul, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Finset.mul_sum]
    refine sum_mem fun j _ ↦ ?_
    rw [← mul_assoc]
    exact mul_mem (hA i j) (hz j)
  refine ⟨m, hm, fun y hy ↦ ?_, fun y hy i ↦ ?_⟩
  · rw [mem_lattice_iff]
    intro i
    rw [hcomp]
    refine hmul _ (fun i j ↦ hma (Sum.inr (i, j))) _ (fun j ↦ ?_) i
    obtain ⟨a, ha⟩ := hy j
    rw [Function.comp_apply, ← ha, ← IsScalarTower.algebraMap_apply]
    exact Subalgebra.algebraMap_mem _ a
  · -- `m y = x_f (m (x_f⁻¹ y))`
    have hy' : (m : 𝔸ᶠ[E]) • (algebraMap E 𝔸ᶠ[E] ∘ y) = (V.frame.2 : Matrix ι ι 𝔸ᶠ[E]) *ᵥ
        ((m : 𝔸ᶠ[E]) • ((↑V.frame.2⁻¹ : Matrix ι ι 𝔸ᶠ[E]) *ᵥ (algebraMap E 𝔸ᶠ[E] ∘ y))) := by
      rw [mulVec_smul, mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]
    rw [← FiniteAdeleRing.algebraMap_mem_integralAdeles_iff,
      show algebraMap E 𝔸ᶠ[E] ((m • y) i) = _ from congrFun (hcomp y) i, hy']
    exact hmul _ (fun i j ↦ hma (Sum.inl (i, j))) _ (V.mem_lattice_iff.1 hy) i

open scoped Pointwise in
/-- **The lattice of a space is a full lattice**: `Λ_V` is a finitely generated `ℤ`-submodule of
`E^n` spanning it over `ℚ`. -/
instance instIsFullLatticeLattice : (V.lattice.restrictScalars ℤ).IsFullLattice ℚ := by
  -- `𝓞_Eⁿ`, a full lattice as the coordinatewise span of an integral basis
  let Λ₀ : Submodule ℤ (ι → E) :=
    Submodule.pi Set.univ fun _ ↦ Submodule.span ℤ (Set.range (integralBasis E))
  have hΛ₀ (y : ι → E) : y ∈ Λ₀ ↔ ∀ i, y i ∈ (algebraMap (𝓞 E) E).range := by
    simp [Λ₀, Submodule.mem_pi, mem_span_integralBasis]
  obtain ⟨m, hm, hin, hout⟩ := V.exists_nsmul_mem_lattice_and_nsmul_mem_range
  let u : ℚˣ := Units.mk0 (m : ℚ) (Nat.cast_ne_zero.2 hm)
  have hle₁ : u • Λ₀ ≤ V.lattice.restrictScalars ℤ := by
    rintro _ ⟨y, hy, rfl⟩
    simpa [u, Nat.cast_smul_eq_nsmul] using hin y ((hΛ₀ y).1 hy)
  have hle₂ : V.lattice.restrictScalars ℤ ≤ u⁻¹ • Λ₀ := fun y hy ↦
    ⟨m • y, (hΛ₀ _).2 (hout y hy), by simp [u, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, hm]⟩
  have : (V.lattice.restrictScalars ℤ).IsLattice ℚ := Submodule.IsLattice.mono ℚ hle₂
  exact Submodule.IsFullLattice.of_le ℚ hle₁

/-- Finitely many vectors of `E^n` have a common nonzero integer multiple in the lattice `Λ_V`. -/
theorem exists_forall_nsmul_mem_lattice {κ : Type*} [Finite κ] (v : κ → ι → E) :
    ∃ m : ℕ, m ≠ 0 ∧ ∀ j, m • v j ∈ V.lattice := by
  obtain ⟨r, hr, h⟩ := Submodule.IsLattice.exists_ne_zero_forall_smul_mem ℚ
    (V.lattice.restrictScalars ℤ) Submodule.IsFullLattice.span_eq_top
    (Submodule.fg_span (Set.finite_range v))
  have hmem (j : κ) : r • v j ∈ V.lattice := h _ (Submodule.subset_span (Set.mem_range_self j))
  refine ⟨r.natAbs, Int.natAbs_ne_zero.2 hr, fun j ↦ ?_⟩
  -- `|r|` is `r` or `-r`.
  rw [← natCast_zsmul, Int.natCast_natAbs]
  obtain h_abs | h_abs := abs_choice r
  · simpa only [h_abs] using hmem j
  · simpa only [h_abs, neg_smul, neg_mem_iff] using hmem j

end TauCeti.FramedHermitianSpace
