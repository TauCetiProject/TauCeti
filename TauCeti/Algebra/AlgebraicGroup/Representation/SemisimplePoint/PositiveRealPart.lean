/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.RealPart.Positive
public import TauCeti.Algebra.AlgebraicGroup.Representation.SemisimplePoint.Diagonalizable
public import TauCeti.Algebra.AlgebraicGroup.Representation.WeightPattern
import Mathlib.Algebra.DirectSum.LinearMap
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Semisimple
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.Points
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Hom
import TauCeti.Algebra.AlgebraicGroup.Representation.Tannaka.PointFaithful
import TauCeti.Algebra.Coalgebra.Comodule.Transport
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.LinearAlgebra.Charpoly.Roots
import TauCeti.LinearAlgebra.Eigenspace.Split
import TauCeti.LinearAlgebra.Eigenspace.Trace
import TauCeti.LinearAlgebra.Submodule.EqOn

/-!
# The positive real part of a semisimple point

A semisimple point of a complex affine algebraic group has a positive real part. On the
eigenspace of the original point for an eigenvalue `μ`, its positive real part acts by `‖μ‖`.
The construction uses the diagonalizable Zariski closure of the powers of the original point,
whose character group is the group of its eigenvalues. Taking complex absolute values on
this character group defines a point of that subgroup.

## References

* D. Ciubotaru and M. Harris, *On the generalized Ramanujan and Arthur conjectures over
  function fields*, arXiv:2311.15300, §6 and Proposition 10.2.
-/

public section

open Module WithConv

namespace TauCeti.HopfAlgebra

open DiagonalizableGroup

section General

variable {H : Type*} [Semiring H] [_root_.HopfAlgebra ℂ H]
variable {s r r' : WithConv (H →ₐ[ℂ] ℂ)}

/-- A point `r` is a positive real part of `s` if it acts on each eigenspace of `s` in
each finite-dimensional comodule by the absolute value of the eigenvalue. Finite-dimensional
comodules in the universe of the base field suffice, since every finite-dimensional comodule is
isomorphic to one in that universe. -/
def IsPositiveRealPart (s r : WithConv (H →ₐ[ℂ] ℂ)) : Prop :=
  ∀ (M : Type) [AddCommGroup M] [Module ℂ M] [Comodule ℂ H M] [Module.Finite ℂ M]
    (μ : ℂ) (v : M), v ∈ (Comodule.basePointsRepresentation M s).eigenspace μ →
      Comodule.basePointsRepresentation M r v = (‖μ‖ : ℂ) • v

/-- The positive real part is characterized by its action in each finite-dimensional comodule. -/
theorem isPositiveRealPart_iff :
    IsPositiveRealPart s r ↔
      ∀ (M : Type) [AddCommGroup M] [Module ℂ M] [Comodule ℂ H M] [Module.Finite ℂ M]
        (μ : ℂ) (v : M), v ∈ (Comodule.basePointsRepresentation M s).eigenspace μ →
          Comodule.basePointsRepresentation M r v = (‖μ‖ : ℂ) • v :=
  (Iff.rfl)

/-- The positive real part acts on an eigenspace by the absolute value of the eigenvalue. -/
theorem IsPositiveRealPart.apply_of_mem_eigenspace (hr : IsPositiveRealPart s r)
    {M : Type*} [AddCommGroup M] [Module ℂ M] [Comodule ℂ H M]
    {μ : ℂ} {v : M} (hv : v ∈ (Comodule.basePointsRepresentation M s).eigenspace μ) :
    Comodule.basePointsRepresentation M r v = (‖μ‖ : ℂ) • v := by
  -- Use the additive group induced by the complex scalar action to obtain projectivity.
  have : Module.Projective ℂ H :=
    let _ : AddCommGroup H := Module.addCommMonoidToAddCommGroup ℂ
    inferInstance
  obtain ⟨N, hN, hvN⟩ := Subcomodule.exists_finite_subcomodule_mem (R := ℂ) (C := H) v
  have : Module.Finite ℂ N := hN
  let w : N := ⟨v, hvN⟩
  have hw : w ∈ (Comodule.basePointsRepresentation N s).eigenspace μ :=
    End.mem_eigenspace_iff.mpr (Subtype.ext (by
      simpa only [Subcomodule.coe_basePointsRepresentation, SetLike.val_smul] using
        End.mem_eigenspace_iff.mp hv))
  let : Small.{0} N := Module.Finite.small ℂ N
  let f : Comodule.Hom ℂ H N (Shrink.{0} N) := Comodule.toShrink ℂ H N
  have hf : Function.Injective f.toLinearMap := (Comodule.toShrink_bijective ℂ H N).injective
  have hw' : f w ∈ (Comodule.basePointsRepresentation (Shrink.{0} N) s).eigenspace μ := by
    rw [End.mem_eigenspace_iff, ← f.map_basePointsRepresentation s,
      End.mem_eigenspace_iff.mp hw, map_smul]
  have hact : Comodule.basePointsRepresentation N r w = (‖μ‖ : ℂ) • w := by
    apply hf
    rw [Comodule.Hom.coe_toLinearMap, f.map_basePointsRepresentation, map_smul]
    exact hr (Shrink.{0} N) μ (f w) hw'
  simpa only [Subcomodule.coe_basePointsRepresentation, SetLike.val_smul] using
    congrArg Subtype.val hact

/-- Precomposition by a bialgebra morphism preserves the positive real part condition. -/
theorem IsPositiveRealPart.mapDomain {H' : Type*} [Semiring H'] [_root_.HopfAlgebra ℂ H']
    (hr : IsPositiveRealPart s r) (π : H' →ₐc[ℂ] H) :
    IsPositiveRealPart (BialgHom.mapDomain π s) (BialgHom.mapDomain π r) := by
  intro M _ _ _ _ μ v hv
  rw [← Comodule.basePointsRepresentation_corestrict π s] at hv
  rw [← Comodule.basePointsRepresentation_corestrict π r]
  let : Comodule ℂ H M := Comodule.Corestrict π.toCoalgHom
  exact hr M μ v hv

/-- Under a homomorphism from a diagonalizable group, the image of a positive real part
has the prescribed action on eigenspaces in the target group. -/
theorem isPositiveRealPart_mapDomain_positiveRealPart {X : Type*} [Group X]
    (π : H →ₐc[ℂ] MonoidAlgebra ℂ X) (t : WithConv (MonoidAlgebra ℂ X →ₐ[ℂ] ℂ)) :
    IsPositiveRealPart (BialgHom.mapDomain π t)
      (BialgHom.mapDomain π (DiagonalizableGroup.positiveRealPart t)) := by
  classical
  intro M _ _ _ _ μ v hv
  let χ (x : X) : ℂ := charOfPoint t.ofConv x
  let ρ := Comodule.basePointsRepresentation (R := ℂ) (H := H) M
  let W := weightSpace M π.toCoalgHom
  let V (a : ℂ) := ⨆ x, ⨆ _ : χ x = a, W x
  have hweight (x : X) (w : M) (hw : w ∈ W x) :
      ρ (BialgHom.mapDomain π t) w = χ x • w := by
    rw [basePointsRepresentation_mapDomain_of_mem_weightSpace π t hw, Units.smul_def]
  have hV : DirectSum.IsInternal V := (isInternal_weightSpace M π.toCoalgHom).iSup_fiber χ
  have heig : V = fun a ↦ (ρ (BialgHom.mapDomain π t)).eigenspace a :=
    ((ρ (BialgHom.mapDomain π t)).eigenspaces_iSupIndep.le_iff_eq_of_iSup_eq_top
      hV.submodule_iSup_eq_top).mp fun a ↦ iSup₂_le fun x hxa w hw ↦
        End.mem_eigenspace_iff.mpr (hxa ▸ hweight x w hw)
  have hle : V μ ≤ (ρ (BialgHom.mapDomain π (DiagonalizableGroup.positiveRealPart t))).eigenspace
      (‖μ‖ : ℂ) := by
    refine iSup₂_le fun x hxa w hw ↦ End.mem_eigenspace_iff.mpr ?_
    rw [basePointsRepresentation_mapDomain_of_mem_weightSpace π _ hw, Units.smul_def,
      charOfPoint_apply_coe, positiveRealPart_apply_single_one,
      (charOfPoint_apply_coe t.ofConv x).symm.trans hxa]
  exact End.mem_eigenspace_iff.mp (hle ((congrFun heig μ).symm ▸ hv))

/-- A semisimple point has at most one positive real part. -/
theorem IsPositiveRealPart.unique (hr : IsPositiveRealPart s r)
    (hs : IsSemisimplePoint s) (hr' : IsPositiveRealPart s r') : r = r' := by
  -- The complex module is free using the additive group induced by its scalar action.
  have : Module.Free ℂ H :=
    let _ : AddCommGroup H := Module.addCommMonoidToAddCommGroup ℂ
    inferInstance
  apply Tannaka.fgPoint_ext_of_forall_ofLinearEquiv_pointsAction ℂ H ℂ
  intro M
  have heq : Comodule.basePointsRepresentation M r = Comodule.basePointsRepresentation M r' :=
    Submodule.hom_ext_of_iSup_eq_top
      hs.iSup_eigenspace_basePointsRepresentation_eq_top
      fun _ _ hv ↦ (hr.apply_of_mem_eigenspace hv).trans (hr'.apply_of_mem_eigenspace hv).symm
  rw [Comodule.basePointsRepresentation_eq_conj_endOfPoint,
    Comodule.basePointsRepresentation_eq_conj_endOfPoint] at heq
  apply congrArg LinearMap.GeneralLinearGroup.ofLinearEquiv
  apply LinearEquiv.toLinearMap_injective
  simpa only [Comodule.pointsAction_toLinearMap] using (TensorProduct.lid ℂ M).conj.injective heq

section Eigenspace

variable {M : Type*} [AddCommGroup M] [Module ℂ M] [Comodule ℂ H M]

/-- The norm eigenspace of the original point maps into the eigenspace of its positive real
part at that norm. -/
theorem IsPositiveRealPart.normEigenspace_le_eigenspace (hr : IsPositiveRealPart s r) (a : ℝ) :
    (Comodule.basePointsRepresentation M s).normEigenspace a ≤
      (Comodule.basePointsRepresentation M r).eigenspace (a : ℂ) :=
  End.normEigenspace_le_iff.mpr fun _ h _ hv ↦
    End.mem_eigenspace_iff.mpr (h ▸ hr.apply_of_mem_eigenspace hv)

/-- The eigenspaces of the positive real part are precisely the sums of eigenspaces
of the original point grouped by absolute value. -/
theorem IsPositiveRealPart.normEigenspace_eq_eigenspace (hr : IsPositiveRealPart s r)
    (hs : IsSemisimplePoint s) (a : ℝ) :
    (Comodule.basePointsRepresentation M s).normEigenspace a =
      (Comodule.basePointsRepresentation M r).eigenspace (a : ℂ) := by
  let ρ := Comodule.basePointsRepresentation (R := ℂ) (H := H) M
  have htop : ⨆ a : ℝ, (ρ s).normEigenspace a = ⊤ := by
    refine eq_top_iff.mpr ?_
    rw [← hs.iSup_eigenspace_basePointsRepresentation_eq_top (M := M)]
    exact iSup_le fun μ ↦ le_iSup_of_le ‖μ‖ ((ρ s).eigenspace_le_normEigenspace μ)
  have hind := (ρ r).eigenspaces_iSupIndep.comp Complex.ofReal_injective
  exact congrFun ((hind.le_iff_eq_of_iSup_eq_top htop).mp
    (fun a ↦ hr.normEigenspace_le_eigenspace a)) a

variable [Module.Finite ℂ M]

/-- The eigenvalues of the positive real part, counted with multiplicity, are the
absolute values of the eigenvalues of the original semisimple point. -/
theorem IsPositiveRealPart.roots_charpoly_eq_map_norm (hr : IsPositiveRealPart s r)
    (hs : IsSemisimplePoint s) :
    (Comodule.basePointsRepresentation M r).charpoly.roots =
      (Comodule.basePointsRepresentation M s).charpoly.roots.map (fun μ ↦ (‖μ‖ : ℂ)) := by
  obtain ⟨b, μ, hb⟩ := End.exists_basis_apply_eq_smul
    (hs.iSup_eigenspace_basePointsRepresentation_eq_top (M := M))
  have hrb (i : Fin (finrank ℂ M)) := hr.apply_of_mem_eigenspace (End.mem_eigenspace_iff.mpr (hb i))
  rw [b.roots_charpoly_of_apply _ hrb, b.roots_charpoly_of_apply _ hb, Multiset.map_map]
  rfl

/-- In a finite-dimensional representation of a semisimple `q`-geometric point, the trace of its
positive real part is the sum of the weight multiplicities times their positive eigenvalues. -/
theorem IsPositiveRealPart.trace_eq_finsum_weightPattern (hr : IsPositiveRealPart s r)
    (hs : IsSemisimplePoint s)
    {q : ℝ} (hq₀ : 0 < q) (hq₁ : q ≠ 1) (hg : IsGeometricPoint q s) :
    LinearMap.trace ℂ M (Comodule.basePointsRepresentation M r) =
      ∑ᶠ i : ℤ, ((Comodule.basePointsRepresentation M s).weightPattern q i : ℂ) *
        (↑(√q ^ i : ℝ) : ℂ) := by
  classical
  let ρ := Comodule.basePointsRepresentation (R := ℂ) (H := H) M
  let W (i : ℤ) := (ρ s).normEigenspace (√q ^ i)
  have htop : ⨆ i, W i = ⊤ := End.iSup_normEigenspace_zpow_eq_top_iff.mpr
    ⟨hs.iSup_eigenspace_basePointsRepresentation_eq_top,
      fun μ hμ ↦ hg.exists_norm_eq M
        ((Comodule.hasEigenvalue_endOfPoint_iff_basePointsRepresentation s μ).mpr hμ)⟩
  have hW := End.isInternal_normEigenspace_zpow hq₀ hq₁ htop
  have hfin : {i | W i ≠ ⊥}.Finite :=
    Submodule.finite_ne_bot_of_iSupIndep hW.submodule_iSupIndep
  have hact (i : ℤ) (v : W i) : ρ r v = (↑(√q ^ i : ℝ) : ℂ) • (v : M) :=
    End.mem_eigenspace_iff.mp (hr.normEigenspace_le_eigenspace _ v.property)
  have hmaps (i : ℤ) : Set.MapsTo (ρ r) (W i) (W i) :=
    fun v hv ↦ (hact i ⟨v, hv⟩).symm ▸ (W i).smul_mem _ hv
  rw [LinearMap.trace_eq_sum_trace_restrict' hW hfin hmaps, finsum_eq_sum_of_support_subset]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [End.trace_restrict_eq_mul_finrank_of_le_maxGenEigenspace
      ((hr.normEigenspace_le_eigenspace _).trans End.eigenspace_le_maxGenEigenspace) (hmaps i),
      End.weightPattern_def, mul_comm]
  · intro i hi
    rw [Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    intro h
    apply hi
    have hbot : (Comodule.basePointsRepresentation M s).normEigenspace (√q ^ i) = ⊥ := h
    simp [End.weightPattern_def, hbot]

end Eigenspace

/-- If `r` is a positive real part of `s`, then `g * r * g⁻¹` is a positive real part of
`g * s * g⁻¹`. -/
theorem IsPositiveRealPart.conj (hr : IsPositiveRealPart s r)
    (g : WithConv (H →ₐ[ℂ] ℂ)) :
    IsPositiveRealPart (g * s * g⁻¹) (g * r * g⁻¹) := by
  intro M _ _ _ _ μ v hv
  let ρ := Comodule.basePointsRepresentation (R := ℂ) (H := H) M
  have hw : ρ g⁻¹ (ρ (g * s * g⁻¹) v) = ρ g⁻¹ (μ • v) :=
    congrArg (ρ g⁻¹) (End.mem_eigenspace_iff.mp hv)
  rw [← mul_apply_eq_comp, ← map_mul, ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul,
    map_mul, mul_apply_eq_comp, map_smul] at hw
  have hact := hr M μ (ρ g⁻¹ v) (End.mem_eigenspace_iff.mpr hw)
  calc
    ρ (g * r * g⁻¹) v = ρ g (ρ r (ρ g⁻¹ v)) := by
      simp only [map_mul, mul_apply_eq_comp]
    _ = (‖μ‖ : ℂ) • ρ g (ρ g⁻¹ v) := by rw [hact, map_smul]
    _ = (‖μ‖ : ℂ) • v := by
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]

end General

section Construction

variable {H : Type} [CommRing H] [_root_.HopfAlgebra ℂ H]
variable {s : WithConv (H →ₐ[ℂ] ℂ)}

/-- The positive real part of a semisimple point, formed in the diagonalizable subgroup
generated by its powers. -/
noncomputable def IsSemisimplePoint.positiveRealPart (hs : IsSemisimplePoint s) :
    WithConv (H →ₐ[ℂ] ℂ) :=
  BialgHom.mapDomain hs.diagonalizableHom <| DiagonalizableGroup.positiveRealPart <|
    toConv (point (eigenvalueSubgroup s).subtype)

variable (hs : IsSemisimplePoint s)

/-- The positive real part constructed in the diagonalizable subgroup has the prescribed
action on each eigenspace of the original point. -/
theorem IsSemisimplePoint.isPositiveRealPart : IsPositiveRealPart s hs.positiveRealPart := by
  let t : WithConv (MonoidAlgebra ℂ (eigenvalueSubgroup s) →ₐ[ℂ] ℂ) :=
    toConv (point (eigenvalueSubgroup s).subtype)
  have ht : BialgHom.mapDomain hs.diagonalizableHom t = s := by
    apply WithConv.ext
    ext f
    simpa only [BialgHom.mapDomain_apply, ofConv_toConv, AlgHom.comp_apply, t, point_apply,
      BialgHom.coe_toAlgHom, MonoidAlgebra.lift_apply', MonoidHom.comp_apply,
      Units.coeHom_apply] using hs.lift_diagonalizableHom f
  simpa only [ht, IsSemisimplePoint.positiveRealPart] using
    isPositiveRealPart_mapDomain_positiveRealPart hs.diagonalizableHom t

/-- The positive real part of a semisimple point is itself semisimple. -/
theorem IsSemisimplePoint.isSemisimplePoint_positiveRealPart :
    IsSemisimplePoint hs.positiveRealPart :=
  (DiagonalizableGroup.isSemisimplePoint _).mapDomain _

/-- The canonical positive real part can be computed from any point of a diagonalizable group
that maps to `s` under a group homomorphism. -/
theorem IsSemisimplePoint.positiveRealPart_eq_mapDomain
    {X : Type*} [Group X] (π : H →ₐc[ℂ] MonoidAlgebra ℂ X)
    (t : WithConv (MonoidAlgebra ℂ X →ₐ[ℂ] ℂ))
    (h : BialgHom.mapDomain π t = s) :
    hs.positiveRealPart = BialgHom.mapDomain π (DiagonalizableGroup.positiveRealPart t) :=
  hs.isPositiveRealPart.unique hs (h ▸ isPositiveRealPart_mapDomain_positiveRealPart π t)

/-- Taking the positive real part of a semisimple point commutes with affine group
homomorphisms. -/
theorem IsSemisimplePoint.positiveRealPart_mapDomain
    {H' : Type} [CommRing H'] [_root_.HopfAlgebra ℂ H'] (π : H' →ₐc[ℂ] H) :
    (hs.mapDomain π).positiveRealPart = BialgHom.mapDomain π hs.positiveRealPart :=
  (hs.mapDomain π).isPositiveRealPart.unique (hs.mapDomain π) (hs.isPositiveRealPart.mapDomain π)

/-- Taking the positive real part of a semisimple point commutes with conjugation. -/
theorem IsSemisimplePoint.positiveRealPart_conj
    (g : WithConv (H →ₐ[ℂ] ℂ)) :
    ((isSemisimplePoint_conj_iff s g).mpr hs).positiveRealPart =
      g * hs.positiveRealPart * g⁻¹ :=
  let hconj := (isSemisimplePoint_conj_iff s g).mpr hs
  hconj.isPositiveRealPart.unique hconj (hs.isPositiveRealPart.conj g)

/-- A semisimple point of a complex affine algebraic group has a unique positive real part. -/
theorem IsSemisimplePoint.existsUnique_isPositiveRealPart (hs : IsSemisimplePoint s) :
    ∃! r, IsPositiveRealPart s r :=
  ⟨hs.positiveRealPart, hs.isPositiveRealPart, fun _ hr ↦ hr.unique hs hs.isPositiveRealPart⟩

end Construction

end TauCeti.HopfAlgebra
