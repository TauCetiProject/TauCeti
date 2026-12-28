/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Norm
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Functoriality
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.RealPart.Point
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Semisimple
public import TauCeti.Algebra.AlgebraicGroup.Representation.SemisimplePoint.Diagonalizable
public import TauCeti.Algebra.AlgebraicGroup.Representation.WeightPattern
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.RealPart.Eigenvalue
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.Points
import TauCeti.Algebra.AlgebraicGroup.Representation.Tannaka.PointFaithful
import TauCeti.Analysis.SpecialFunctions.Complex.CpowCharacter
import TauCeti.LinearAlgebra.Eigenspace.EigenPart.Basic
import TauCeti.LinearAlgebra.Eigenspace.Split
import TauCeti.LinearAlgebra.Submodule.EqOn

/-!
# The positive real part of a semisimple complex point

The positive real part of a semisimple point acts on each eigenspace in each representation
by the absolute value of the original eigenvalue. It is constructed inside the diagonalizable
closure of the powers of the point (`IsSemisimplePoint.diagonalizableHom`) using the norm
character of its eigenvalue group. This
constructs the positive factor of torus polar decomposition for any semisimple point of an
affine group over ℂ, and the eigenspace condition characterizes it uniquely. For a
semisimple `q`-geometric point with `0 < q` and `q ≠ 1`, the trace of its positive real part
in a representation is the sum of the powers of `√q` weighted by the weight pattern.

## References

* D. Ciubotaru and M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300v1, §6 and §10.1.
-/

public section

open WithConv Module

namespace TauCeti.HopfAlgebra

section Semiring

variable {H : Type*} [Semiring H] [_root_.HopfAlgebra ℂ H]
  {s r : WithConv (H →ₐ[ℂ] ℂ)}

/-- A point is a positive real part of `s` if it acts on each eigenspace of `s` by the norm of
the corresponding eigenvalue in every finite-dimensional representation. The finite-dimensional
comodules in the universe of ℂ suffice by `IsPositiveRealPart.eigenspace_le`. -/
def IsPositiveRealPart (s r : WithConv (H →ₐ[ℂ] ℂ)) : Prop :=
  ∀ (M : Type) [AddCommGroup M] [Module ℂ M] [Comodule ℂ H M] [Module.Finite ℂ M]
    (μ : ℂ) (x : M), x ∈ (Comodule.basePointsRepresentation M s).eigenspace μ →
      Comodule.basePointsRepresentation M r x = (‖μ‖ : ℂ) • x

/-- The positive real part condition expressed as inclusion of eigenspaces. -/
theorem isPositiveRealPart_iff :
    IsPositiveRealPart s r ↔
      ∀ (M : Type) [AddCommGroup M] [Module ℂ M] [Comodule ℂ H M] [Module.Finite ℂ M] (μ : ℂ),
        (Comodule.basePointsRepresentation M s).eigenspace μ ≤
          (Comodule.basePointsRepresentation M r).eigenspace (‖μ‖ : ℂ) := by
  constructor
  · intro h M _ _ _ _ μ x hx
    exact End.mem_eigenspace_iff.mpr (h M μ x hx)
  · intro h M _ _ _ _ μ x hx
    exact End.mem_eigenspace_iff.mp (h M μ hx)

/-- On a finite-dimensional comodule in any universe, each eigenspace of the original point
lies in the eigenspace of its positive real part at the norm of the eigenvalue. -/
theorem IsPositiveRealPart.eigenspace_le (hr : IsPositiveRealPart s r)
    (M : Type*) [AddCommGroup M] [Module ℂ M] [Comodule ℂ H M] [Module.Finite ℂ M] (μ : ℂ) :
    (Comodule.basePointsRepresentation M s).eigenspace μ ≤
      (Comodule.basePointsRepresentation M r).eigenspace (‖μ‖ : ℂ) := by
  let : Small.{0} M := Module.Finite.small ℂ M
  let f := Comodule.toShrink ℂ H M
  have hcomm (g : WithConv (H →ₐ[ℂ] ℂ)) (x : M) :
      f (Comodule.basePointsRepresentation M g x) =
        Comodule.basePointsRepresentation (Shrink.{0} M) g (f x) := by
    rw [Comodule.basePointsRepresentation_apply_eq_tensorComponent,
      Comodule.basePointsRepresentation_apply_eq_tensorComponent,
      ← Comodule.coactComponent_apply, ← Comodule.coactComponent_apply]
    exact f.map_coactComponent _ _
  intro x hx
  have hx' : f x ∈ (Comodule.basePointsRepresentation (Shrink.{0} M) s).eigenspace μ := by
    rw [End.mem_eigenspace_iff, ← hcomm, End.mem_eigenspace_iff.mp hx, map_smul]
  apply End.mem_eigenspace_iff.mpr
  apply (Comodule.toShrink_bijective ℂ H M).injective
  rw [hcomm, map_smul]
  exact hr (Shrink.{0} M) μ (f x) hx'

/-- A positive real part acts on the sum of the eigenspaces at eigenvalues of norm `c` by
the scalar `c`. -/
theorem IsPositiveRealPart.normEigenspace_le_eigenspace (hr : IsPositiveRealPart s r)
    (M : Type*) [AddCommGroup M] [Module ℂ M] [Comodule ℂ H M] [Module.Finite ℂ M] (c : ℝ) :
    (Comodule.basePointsRepresentation M s).normEigenspace c ≤
      (Comodule.basePointsRepresentation M r).eigenspace (c : ℂ) :=
  End.normEigenspace_le_iff.mpr fun μ hμ ↦ hμ ▸ hr.eigenspace_le M μ

/-- The eigenspace condition is preserved by homomorphisms of affine groups. -/
theorem IsPositiveRealPart.mapDomain {H' : Type*} [Semiring H'] [_root_.HopfAlgebra ℂ H']
    (hr : IsPositiveRealPart s r) (φ : H' →ₐc[ℂ] H) :
    IsPositiveRealPart (BialgHom.mapDomain φ s) (BialgHom.mapDomain φ r) := by
  intro M _ _ _ _ μ x hx
  rw [← Comodule.basePointsRepresentation_corestrict φ s] at hx
  rw [← Comodule.basePointsRepresentation_corestrict φ r]
  let : Comodule ℂ H M := Comodule.Corestrict φ.toCoalgHom
  exact hr M μ x hx

/-- The product of positive real parts satisfies the eigenspace condition for the product of
the original points when those points commute and the first is semisimple. -/
theorem IsPositiveRealPart.mul_of_commute {u r' : WithConv (H →ₐ[ℂ] ℂ)}
    (hr : IsPositiveRealPart s r) (hr' : IsPositiveRealPart u r')
    (hs : IsSemisimplePoint s) (h : Commute s u) : IsPositiveRealPart (s * u) (r * r') := by
  intro M _ _ _ _ μ x hx
  let ρ := Comodule.basePointsRepresentation (R := ℂ) (H := H) M
  let E := (ρ (s * u)).eigenspace μ
  have hstable : Set.MapsTo (ρ s) E E :=
    End.mapsTo_genEigenspace_of_comm (((Commute.refl s).mul_right h).map ρ).symm μ 1
  have htop : ⨆ α : ℂ, (ρ s).eigenspace α = ⊤ :=
    (hs.isSemisimple_basePointsRepresentation (M := M)).iSup_eigenspace_eq_top
  have hle : E ≤ (ρ (r * r')).eigenspace (‖μ‖ : ℂ) := by
    refine End.le_of_forall_mem_eigenspace (le_top.trans htop.ge) (fun _ hx ↦ hstable hx) ?_
    intro α y hy hys
    by_cases hy₀ : y = 0
    · simp [hy₀]
    have hα : α ≠ 0 := Comodule.ne_zero_of_hasEigenvalue_basePointsRepresentation
      (End.hasEigenvalue_of_hasEigenvector ⟨hys, hy₀⟩)
    have hprod : ρ (s * u) y = μ • y := End.mem_eigenspace_iff.mp hy
    rw [h.eq, map_mul, mul_apply_eq_comp, End.mem_eigenspace_iff.mp hys, map_smul] at hprod
    have hyu : y ∈ (ρ u).eigenspace (α⁻¹ * μ) := by
      apply End.mem_eigenspace_iff.mpr
      rw [← smul_smul, ← hprod, smul_smul, inv_mul_cancel₀ hα, one_smul]
    have hnorm : ‖α⁻¹ * μ‖ * ‖α‖ = ‖μ‖ := by
      rw [mul_comm, ← norm_mul, ← mul_assoc, mul_inv_cancel₀ hα, one_mul]
    rw [End.mem_eigenspace_iff, map_mul, mul_apply_eq_comp, hr' M _ y hyu, map_smul, hr M α y hys,
      smul_smul, ← Complex.ofReal_mul, hnorm]
  exact End.mem_eigenspace_iff.mp (hle hx)

open DiagonalizableGroup in
/-- If a power of a complex point has real part `ν` after dividing by the exponent, the image
of `q ^ ν` satisfies the positive real part condition for the original point. -/
theorem isPositiveRealPart_mapDomain_realPoint_of_hasRealPart {X : Type*} [Group X]
    {π : H →ₐc[ℂ] MonoidAlgebra ℂ X} {q : ℝ} (hq₀ : 0 < q) (hq₁ : q ≠ 1)
    {ν : Additive X →+ ℝ} (h : HasRealPart (.id ℂ) q π s ν) :
    IsPositiveRealPart s (BialgHom.mapDomain π (toConv (point (R := ℂ) (realPoint q ν)))) := by
  intro M _ _ _ _ μ v hv
  by_cases hv₀ : v = 0
  · simp [hv₀]
  have he : (Comodule.basePointsRepresentation M s).HasEigenvector μ v := ⟨hv, hv₀⟩
  have hμ₀ := norm_pos_iff.mpr (Comodule.ne_zero_of_hasEigenvalue_basePointsRepresentation
    (End.hasEigenvalue_of_hasEigenvector he))
  let positiveFactor := toConv (point (R := ℂ) (realPoint q ν))
  have hμ := h.eigenspace_le μ hv
  have hval (x : X) (hx : ν (.ofMul x) = Real.logb q ‖μ‖)
      (w : M) (hw : w ∈ weightSpace M π.toCoalgHom x) :
      Comodule.basePointsRepresentation M (BialgHom.mapDomain π positiveFactor) w =
        (‖μ‖ : ℂ) • w := by
    rw [basePointsRepresentation_mapDomain_of_mem_weightSpace π _ hw]
    dsimp only [positiveFactor]
    rw [charOfPoint_point, Units.smul_def,
      coe_realPoint_apply hq₀, hx, Real.rpow_logb hq₀ hq₁ hμ₀]
  let B := Comodule.basePointsRepresentation M (BialgHom.mapDomain π positiveFactor)
  refine ((Submodule.eqOn_iSup_iff (f := B) (g := (‖μ‖ : ℂ) • (LinearMap.id : End ℂ M))).mpr
    (fun x ↦ Submodule.eqOn_iSup_iff.mpr fun hx w hw ↦ hval x ?_ w hw)) hμ
  simpa only [Set.mem_ofPred_eq, RingHom.id_apply] using hx

open DiagonalizableGroup in
/-- The positive factor of a diagonalizable point satisfies the eigenspace condition
after mapping into the ambient group. -/
theorem isPositiveRealPart_mapDomain_realPoint {X : Type*} [Group X]
    (π : H →ₐc[ℂ] MonoidAlgebra ℂ X) (t : WithConv (MonoidAlgebra ℂ X →ₐ[ℂ] ℂ))
    {q : ℝ} (hq₀ : 0 < q) (hq₁ : q ≠ 1) :
    IsPositiveRealPart (BialgHom.mapDomain π t)
      (BialgHom.mapDomain π (toConv (point (R := ℂ)
        (realPoint q (realPart (.id ℂ) q (charOfPoint t.ofConv)))))) :=
  isPositiveRealPart_mapDomain_realPoint_of_hasRealPart hq₀ hq₁ (hasRealPart_mapDomain _ q π t)

/-- The eigenvalues of a positive real part are the norms of the original eigenvalues, with
multiplicities. -/
theorem IsPositiveRealPart.roots_charpoly_eq_map_norm (hr : IsPositiveRealPart s r)
    (hs : IsSemisimplePoint s) (M : Type*) [AddCommGroup M] [Module ℂ M] [Comodule ℂ H M]
    [Module.Finite ℂ M] :
    (Comodule.basePointsRepresentation M r).charpoly.roots =
      (Comodule.basePointsRepresentation M s).charpoly.roots.map (fun z ↦ (‖z‖ : ℂ)) :=
  End.roots_charpoly_eq_map_of_eigenspace_le _
    (hs.isSemisimple_basePointsRepresentation (M := M)).iSup_eigenspace_eq_top
    (hr.eigenspace_le M)

/-- For a semisimple `q`-geometric point with `0 < q` and `q ≠ 1`, the trace of its positive
real part is the sum of powers of `√q` weighted by the weight pattern. -/
theorem IsPositiveRealPart.trace_eq_finsum_weightPattern (hr : IsPositiveRealPart s r)
    (hs : IsSemisimplePoint s) {q : ℝ} (hq₀ : 0 < q) (hq₁ : q ≠ 1)
    (hg : IsGeometricPoint q s) (M : Type*) [AddCommGroup M] [Module ℂ M] [Comodule ℂ H M]
    [Module.Finite ℂ M] :
    LinearMap.trace ℂ M (Comodule.basePointsRepresentation M r) =
      ∑ᶠ i : ℤ, ((Comodule.basePointsRepresentation M s).weightPattern q i : ℂ) *
        (√q ^ i : ℝ) :=
  End.trace_eq_finsum_weightPattern_of_le_eigenspace hq₀ hq₁
    (fun i ↦ ((√q ^ i : ℝ) : ℂ))
    (End.iSup_normEigenspace_zpow_eq_top_iff.mpr
      ⟨(hs.isSemisimple_basePointsRepresentation (M := M)).iSup_eigenspace_eq_top,
        fun μ hμ ↦ hg.exists_norm_eq M
          ((Comodule.hasEigenvalue_endOfPoint_iff_basePointsRepresentation s μ).mpr hμ)⟩)
    (fun _ ↦ hr.normEigenspace_le_eigenspace M _)

end Semiring

/-- Two positive real parts of a semisimple point agree, since the eigenspaces span each
finite-dimensional representation. -/
theorem IsPositiveRealPart.unique {H : Type*} [Semiring H] [_root_.HopfAlgebra ℂ H]
    {s r r' : WithConv (H →ₐ[ℂ] ℂ)} (hr : IsPositiveRealPart s r) (hr' : IsPositiveRealPart s r')
    (hs : IsSemisimplePoint s) : r = r' := by
  let : AddCommGroup H := Module.addCommMonoidToAddCommGroup ℂ
  let : Module.Free ℂ H := inferInstance
  apply Tannaka.fgPoint_ext_of_forall_ofLinearEquiv_pointsAction ℂ H ℂ
  intro M
  have h :
      Comodule.basePointsRepresentation M r = Comodule.basePointsRepresentation M r' :=
    Submodule.hom_ext_of_iSup_eq_top
      (hs.isSemisimple_basePointsRepresentation (M := M)).iSup_eigenspace_eq_top
      fun μ _ hx ↦ (End.mem_eigenspace_iff.mp (hr.eigenspace_le M μ hx)).trans
        (End.mem_eigenspace_iff.mp (hr'.eigenspace_le M μ hx)).symm
  rw [Comodule.basePointsRepresentation_eq_conj_endOfPoint,
    Comodule.basePointsRepresentation_eq_conj_endOfPoint] at h
  apply congrArg LinearMap.GeneralLinearGroup.ofLinearEquiv
  apply LinearEquiv.toLinearMap_injective
  simpa only [Comodule.pointsAction_toLinearMap] using (TensorProduct.lid ℂ M).conj.injective h

/-- Simultaneously conjugating the original point and its positive real part preserves the
eigenspace condition. -/
theorem IsPositiveRealPart.conj {H : Type*} [Semiring H] [_root_.HopfAlgebra ℂ H]
    {s r : WithConv (H →ₐ[ℂ] ℂ)} (hr : IsPositiveRealPart s r) (g : WithConv (H →ₐ[ℂ] ℂ)) :
    IsPositiveRealPart (g * s * g⁻¹) (g * r * g⁻¹) := by
  intro M _ _ _ _ μ x hx
  let ρ := Comodule.basePointsRepresentation (R := ℂ) (H := H) M
  have hintertwine : (ρ s).comp (ρ g⁻¹) = (ρ g⁻¹).comp (ρ (g * s * g⁻¹)) := by
    simp only [← End.mul_eq_comp, ← map_mul, ← mul_assoc, inv_mul_cancel, one_mul]
  have hy : ρ g⁻¹ x ∈ (ρ s).eigenspace μ :=
    End.mapsTo_genEigenspace_of_comp (ρ g⁻¹) hintertwine μ 1 hx
  simpa only [map_mul, mul_apply_eq_comp, map_smul, Representation.self_inv_apply ρ g x] using
    congrArg (ρ g) (hr M μ (ρ g⁻¹ x) hy)

variable {H : Type} [CommRing H] [_root_.HopfAlgebra ℂ H]
  {s r : WithConv (H →ₐ[ℂ] ℂ)}

/-- The positive real part obtained by taking norms on the character group of the
diagonalizable closure of the powers of `s`. -/
noncomputable def IsSemisimplePoint.positiveRealPart (hs : IsSemisimplePoint s) :
    WithConv (H →ₐ[ℂ] ℂ) :=
  BialgHom.mapDomain hs.diagonalizableHom (toConv (DiagonalizableGroup.point (R := ℂ)
    ((normCpowCharacter ℂ 1).toMonoidHom.comp (eigenvalueSubgroup s).subtype)))

/-- The positive real part acts by the norm of the eigenvalue on every eigenvector. -/
@[simp]
theorem IsSemisimplePoint.isPositiveRealPart_positiveRealPart (hs : IsSemisimplePoint s) :
    IsPositiveRealPart s hs.positiveRealPart := by
  intro M _ _ _ _ μ x hx
  by_cases hx₀ : x = 0
  · simp [hx₀]
  have he : (Comodule.basePointsRepresentation M s).HasEigenvector μ x := ⟨hx, hx₀⟩
  obtain ⟨z, hz⟩ := exists_eigenvalueSubgroup_eq_of_hasEigenvalue
    (End.hasEigenvalue_of_hasEigenvector he)
  rw [← hz] at hx ⊢
  rw [← hs.weightSpace_diagonalizableHom M z] at hx
  rw [IsSemisimplePoint.positiveRealPart,
    DiagonalizableGroup.basePointsRepresentation_mapDomain_of_mem_weightSpace _ _ hx,
    Units.smul_def, DiagonalizableGroup.charOfPoint_point]
  exact congrArg (· • x)
    ((coe_normCpowCharacter_apply ℂ 1 (z : ℂˣ)).trans (Complex.cpow_one _))

/-- A point satisfying the eigenspace condition is the constructed positive real part. -/
theorem IsPositiveRealPart.eq_positiveRealPart (hr : IsPositiveRealPart s r)
    (hs : IsSemisimplePoint s) : r = hs.positiveRealPart :=
  hr.unique hs.isPositiveRealPart_positiveRealPart hs

/-- For a semisimple point, the eigenspace condition characterizes its positive real part. -/
theorem IsSemisimplePoint.isPositiveRealPart_iff_eq (hs : IsSemisimplePoint s) :
    IsPositiveRealPart s r ↔ r = hs.positiveRealPart :=
  ⟨fun hr ↦ hr.eq_positiveRealPart hs, fun h ↦ h ▸ hs.isPositiveRealPart_positiveRealPart⟩

/-- Taking the positive real part preserves products of commuting semisimple points. -/
theorem IsSemisimplePoint.positiveRealPart_mul_of_commute {u : WithConv (H →ₐ[ℂ] ℂ)}
    (hs : IsSemisimplePoint s) (hu : IsSemisimplePoint u) (h : Commute s u) :
    (hs.mul_of_commute hu h).positiveRealPart = hs.positiveRealPart * hu.positiveRealPart :=
  ((hs.isPositiveRealPart_positiveRealPart.mul_of_commute
    hu.isPositiveRealPart_positiveRealPart hs h).eq_positiveRealPart (hs.mul_of_commute hu h)).symm

/-- The positive real part is semisimple. -/
@[simp]
theorem IsSemisimplePoint.isSemisimplePoint_positiveRealPart (hs : IsSemisimplePoint s) :
    IsSemisimplePoint hs.positiveRealPart :=
  (DiagonalizableGroup.isSemisimplePoint _).mapDomain hs.diagonalizableHom

/-- A semisimple complex point has a unique positive real part. -/
theorem existsUnique_positiveRealPart (hs : IsSemisimplePoint s) :
    ∃! r, IsPositiveRealPart s r :=
  ⟨hs.positiveRealPart, hs.isPositiveRealPart_positiveRealPart,
    fun _ hr ↦ hr.eq_positiveRealPart hs⟩

/-- Taking the positive real part commutes with homomorphisms of affine groups. -/
theorem IsSemisimplePoint.positiveRealPart_mapDomain {H' : Type} [CommRing H']
    [_root_.HopfAlgebra ℂ H'] (hs : IsSemisimplePoint s) (φ : H' →ₐc[ℂ] H) :
    (hs.mapDomain φ).positiveRealPart = BialgHom.mapDomain φ hs.positiveRealPart :=
  (hs.mapDomain φ).isPositiveRealPart_positiveRealPart.unique
    (hs.isPositiveRealPart_positiveRealPart.mapDomain φ) (hs.mapDomain φ)

/-- Taking the positive real part commutes with conjugation. -/
@[simp]
theorem IsSemisimplePoint.positiveRealPart_conj {g : WithConv (H →ₐ[ℂ] ℂ)}
    (hs : IsSemisimplePoint (g * s * g⁻¹)) :
    hs.positiveRealPart = g * ((isSemisimplePoint_conj_iff s g).mp hs).positiveRealPart * g⁻¹ :=
  hs.isPositiveRealPart_positiveRealPart.unique
    (((isSemisimplePoint_conj_iff s g).mp hs).isPositiveRealPart_positiveRealPart.conj g) hs

section Diagonalizable

open DiagonalizableGroup

/-- Taking the positive real part commutes with precomposition on characters. In particular,
a Weyl group element acts on torus points by precomposition with its inverse on characters, so
this gives Weyl equivariance. -/
theorem positiveRealPart_pointsMap {X Y : Type} [CommGroup X] [CommGroup Y] (φ : X →* Y)
    (t : WithConv (MonoidAlgebra ℂ Y →ₐ[ℂ] ℂ)) :
    (DiagonalizableGroup.isSemisimplePoint (pointsMap φ t)).positiveRealPart =
      pointsMap φ (DiagonalizableGroup.isSemisimplePoint t).positiveRealPart :=
  (DiagonalizableGroup.isSemisimplePoint t).positiveRealPart_mapDomain
    (MonoidAlgebra.mapDomainBialgHom ℂ φ)

/-- The positive real part of a point on a diagonalizable subgroup is the image of its
positive factor in polar decomposition. -/
theorem positiveRealPart_mapDomain_realPoint {X : Type*} [CommGroup X]
    (π : H →ₐc[ℂ] MonoidAlgebra ℂ X) (t : WithConv (MonoidAlgebra ℂ X →ₐ[ℂ] ℂ))
    {q : ℝ} (hq₀ : 0 < q) (hq₁ : q ≠ 1) :
    ((DiagonalizableGroup.isSemisimplePoint t).mapDomain π).positiveRealPart =
      BialgHom.mapDomain π (toConv (point (R := ℂ)
        (realPoint q (realPart (.id ℂ) q (charOfPoint t.ofConv))))) :=
  IsPositiveRealPart.unique (IsSemisimplePoint.isPositiveRealPart_positiveRealPart _)
    (isPositiveRealPart_mapDomain_realPoint π t hq₀ hq₁)
    ((DiagonalizableGroup.isSemisimplePoint t).mapDomain π)

/-- A character evaluated at the positive real part of a diagonalizable point is the
absolute value of its evaluation at the original point. -/
@[simp]
theorem positiveRealPart_apply_single {X : Type} [CommGroup X]
    (t : WithConv (MonoidAlgebra ℂ X →ₐ[ℂ] ℂ)) (x : X) :
    (DiagonalizableGroup.isSemisimplePoint t).positiveRealPart.ofConv (MonoidAlgebra.single x 1) =
      (‖t.ofConv (MonoidAlgebra.single x 1)‖ : ℂ) := by
  have h := positiveRealPart_mapDomain_realPoint (BialgHom.id ℂ (MonoidAlgebra ℂ X)) t
    (q := 2) zero_lt_two (by norm_num)
  have he : (DiagonalizableGroup.isSemisimplePoint t).positiveRealPart =
      toConv (point (R := ℂ) (realPoint 2 (realPart (.id ℂ) 2 (charOfPoint t.ofConv)))) := by
    simpa [BialgHom.mapDomain_apply] using h
  rw [he, ofConv_toConv, point_single_one, coe_realPoint_apply zero_lt_two,
    ← charOfPoint_apply_coe]
  exact congrArg Complex.ofReal
    (norm_apply_eq_rpow_realPart (RingHom.id ℂ) zero_lt_two (by norm_num)
      (charOfPoint t.ofConv) x).symm

/-- On a fixed diagonalizable subgroup, taking the positive real part preserves multiplication
after mapping into the ambient group. -/
theorem positiveRealPart_mapDomain_mul {X : Type*} [CommGroup X]
    (π : H →ₐc[ℂ] MonoidAlgebra ℂ X)
    (t u : WithConv (MonoidAlgebra ℂ X →ₐ[ℂ] ℂ)) :
    ((DiagonalizableGroup.isSemisimplePoint (t * u)).mapDomain π).positiveRealPart =
      ((DiagonalizableGroup.isSemisimplePoint t).mapDomain π).positiveRealPart *
        ((DiagonalizableGroup.isSemisimplePoint u).mapDomain π).positiveRealPart := by
  simpa only [map_mul] using
    ((DiagonalizableGroup.isSemisimplePoint t).mapDomain π).positiveRealPart_mul_of_commute
      ((DiagonalizableGroup.isSemisimplePoint u).mapDomain π)
      ((Commute.all t u).map (BialgHom.mapDomain π))

end Diagonalizable

/-- The positive real part of the identity is the identity. -/
@[simp]
theorem positiveRealPart_one :
    (isSemisimplePoint_one (k := ℂ) (H := H) (K := ℂ)).positiveRealPart = 1 := by
  let h₁ := isSemisimplePoint_one (k := ℂ) (H := H) (K := ℂ)
  simpa only [one_mul, left_eq_mul] using h₁.positiveRealPart_mul_of_commute h₁ (Commute.refl _)

end TauCeti.HopfAlgebra
