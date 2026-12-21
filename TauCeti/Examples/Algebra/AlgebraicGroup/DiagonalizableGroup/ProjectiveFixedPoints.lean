/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.FixedPoint.Torus
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule.Weight
import TauCeti.Algebra.AlgebraicGroup.Representation.ProjectiveOrbit.HomogeneousIdeal
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra.KrullDimension
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.LinearAlgebra.SymmetricAlgebra.HomogeneousLocalization
import TauCeti.Topology.KrullDimension.Basic

/-!
# Sharpness of the torus fixed-point bound

The diagonal torus of `GL_(n+1)` on the projective space of the standard representation has
exactly `n + 1` closed fixed points, the coordinate lines. This equals the dimension of the
projective space plus one.
-/

public section

open AlgebraicGeometry WithConv TopologicalSpace
open TauCeti.Comodule

namespace TauCeti.Examples.TorusFixedPoints

universe u

section Dimension

variable (k : Type u) [Field k] (n : ℕ)

/-- The projective space of the standard representation of `GL_(n+1)` has dimension `n`. -/
private theorem dimension_projectiveSpace :
    topologicalKrullDim
      (Proj (SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k (Fin (n + 1) → k)))) =
      (n : WithBot ℕ∞) := by
  classical
  refine le_antisymm
    (SymmetricAlgebra.topologicalKrullDim_proj_le_of_finrank_eq_succ (by simp)) ?_
  let b := (Pi.basisFun k (Fin (n + 1))).dualBasis
  let f := _root_.SymmetricAlgebra.ι k (Module.Dual k (Fin (n + 1) → k)) (b 0)
  let e := b.symmetricAlgebraAwayEquiv 0
  let j := Proj.awayι _ f
    (SymmetricAlgebra.ι_mem_homogeneousSubmodule k _ (b 0)) one_pos
  have h := j.isOpenEmbedding.isInducing.topologicalKrullDim_le
  rw [AlgebraicGeometry.topologicalKrullDim_Spec, e.toRingEquiv.ringKrullDim,
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite] at h
  have hcard : Nat.card {j : Fin (n + 1) // j ≠ (0 : Fin (n + 1))} = n := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl (fun j : Fin (n + 1) ↦ j = 0),
      Fintype.card_subtype_eq]
    simp
  simpa [hcard] using h

end Dimension

section Standard

variable (k : Type u) [Field k] [IsAlgClosed k] (n : ℕ)

attribute [local instance] GeneralLinear.standardComodule

private abbrev TorusChars (n : ℕ) : Type u := Multiplicative (ULift.{u} (Fin n) →₀ ℤ)

private abbrev TorusCoord (k : Type u) [Semiring k] (n : ℕ) : Type u :=
  MonoidAlgebra k (TorusChars.{u} n)

private abbrev ProjectiveStandard (k : Type u) [CommRing k] (n : ℕ) :=
  Proj (SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k (Fin n → k)))

noncomputable section

/-- The standard representation of `GL_n` restricted to its diagonal torus. -/
local instance : Comodule k (MonoidAlgebra k (Multiplicative (ULift.{u} (Fin n) →₀ ℤ)))
    (Fin n → k) :=
  Comodule.Corestrict (GeneralLinear.diagonalTorusCoordinateMap (R := k) (N := n)).hom.toCoalgHom

/-- A closed fixed point of the standard diagonal action lies on a coordinate line of
any weight basis with distinct weights. -/
private theorem fixed_mem_range (b : Module.Basis (Fin n) k (Fin n → k))
    (wt : Fin n → TorusChars.{u} n) (hb : ∀ i, b i ∈ weightSpace k _ _ (wt i))
    (hwt : Function.Injective wt) (x : ProjectiveStandard k n)
    (hxc : x ∈ closedPoints _)
    (hfix : ∀ g : WithConv (TorusCoord k n →ₐ[k] k),
      (projectivePointTranslation (H := TorusCoord k n) (M := Fin n → k) g).hom x = x) :
    x ∈ Set.range (fun i ↦ projectiveOrbitMap (H := TorusCoord k n) (b i)
      (b.isUnimodular i) (AlgHom.kernelPoint (Bialgebra.counitAlgHom k (TorusCoord k n)))) := by
  classical
  obtain ⟨m, hm, rfl⟩ :=
    (ProjectiveSpectrum.mem_closedPoints_iff_exists_projectiveOrbitMap_eq
      (H := TorusCoord k n) x).mp hxc
  have hline (g : WithConv (TorusCoord k n →ₐ[k] k)) :
      (k ∙ m).map (basePointsRepresentation (H := TorusCoord k n) _ g) = k ∙ m := by
    apply (projectiveOrbitMap_kernelPoint_eq_one_iff m hm g).mp
    have h := projectivePointTranslation_projectiveOrbitMap_kernelPoint g 1 m hm
    rw [mul_one] at h
    simp only [AlgHom.convOne_def, Algebra.ofId_self, AlgHom.id_comp] at h
    exact h.symm.trans (hfix g)
  obtain ⟨c, hc⟩ := (k ∙ m).exists_mem_groupLikeWeightSpace_of_basePointsRepresentation_stable
    (H := TorusCoord k n) m hm.ne_zero rfl fun g v hv ↦ hline g ▸ Submodule.mem_map_of_mem hv
  obtain ⟨χ, hχ⟩ :=
    MonoidAlgebra.isGroupLikeElem_iff_mem_range_single_one.mp c.isGroupLikeElem_val
  have hc' : c = ⟨MonoidAlgebra.single χ 1, MonoidAlgebra.isGroupLikeElem_single_one χ⟩ :=
    GroupLike.ext hχ.symm
  rw [hc', groupLikeWeightSpace_single_one, b.comoduleWeightSpace_eq_span wt hb] at hc
  have hne : {i | wt i = χ}.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, Set.image_empty, Submodule.span_empty,
      Submodule.mem_bot] at hc
    exact hm.ne_zero hc
  obtain ⟨i, hi⟩ := hne
  have hs : {j | wt j = χ} = {i} := by
    ext j
    exact ⟨fun hj ↦ hwt (hj.trans hi.symm), fun hj ↦ (Set.mem_singleton_iff.mp hj) ▸ hi⟩
  rw [hs, Set.image_singleton] at hc
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hc
  have hau : IsUnit a := isUnit_iff_ne_zero.mpr fun h ↦ hm.ne_zero (by simpa [h] using ha.symm)
  refine ⟨i, ?_⟩
  have heq : k ∙ b i = k ∙ m := ((b.isUnimodular i).span_singleton_eq_iff m).mpr
    ⟨hau.unit, by simpa [Units.smul_def] using ha⟩
  have he := (projectiveOrbitMap_kernelPoint_eq_iff_span_eq (H := TorusCoord k n)
    (b i) (b.isUnimodular i) m hm 1 1).mpr (by simpa only [map_one, one_apply_eq_self] using heq)
  simpa only [AlgHom.convOne_def, Algebra.ofId_self, AlgHom.id_comp] using he

/-- The closed fixed points of the diagonal torus of the standard representation of `GL_n`
are exactly the `n` coordinate points. -/
example : {x : ProjectiveStandard k n | x ∈ closedPoints _ ∧
    ∀ g : WithConv (TorusCoord k n →ₐ[k] k),
      (projectivePointTranslation (H := TorusCoord k n) (M := Fin n → k) g).hom x = x}.encard =
      n := by
  classical
  let b := Pi.basisFun k (Fin n)
  let wt (i : Fin n) : TorusChars.{u} n := Multiplicative.ofAdd (Finsupp.single (ULift.up i) 1)
  have hb (i : Fin n) : b i ∈ weightSpace k (TorusChars.{u} n) (Fin n → k) (wt i) := by
    apply (DiagonalizableGroup.weightSpace_eq_comoduleWeightSpace _ _ _).le
    simpa only [b, wt, Pi.basisFun_apply] using
      GeneralLinear.single_mem_weightSpace_diagonalTorus (k := k) i
  have hwt : Function.Injective wt := fun _ _ h ↦ ULift.up_injective
    (Finsupp.single_left_injective one_ne_zero (Multiplicative.ofAdd.injective h))
  let p (i : Fin n) : ProjectiveStandard k n :=
    projectiveOrbitMap (H := TorusCoord k n) (b i) (b.isUnimodular i)
      (AlgHom.kernelPoint (Bialgebra.counitAlgHom k (TorusCoord k n)))
  have hp : Function.Injective p := by
    intro i j hij
    have he := (projectiveOrbitMap_kernelPoint_eq_iff_span_eq (H := TorusCoord k n)
      (b i) (b.isUnimodular i) (b j) (b.isUnimodular j) 1 1).mp
      (by simpa [p, AlgHom.convOne_def] using hij)
    simp only [map_one, one_apply_eq_self] at he
    by_contra hne
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp
      (he ▸ Submodule.mem_span_singleton_self (b i))
    have heval := congrArg (b.coord i) ha
    simp [Module.Basis.coord_apply, Module.Basis.repr_self, hne] at heval
  have hset : {x : ProjectiveStandard k n | x ∈ closedPoints _ ∧
      ∀ g : WithConv (TorusCoord k n →ₐ[k] k),
        (projectivePointTranslation (H := TorusCoord k n) (M := Fin n → k) g).hom x = x} =
        Set.range p := by
    ext x
    constructor
    · rintro ⟨hxc, hfix⟩
      exact fixed_mem_range k n b wt hb hwt x hxc hfix
    · rintro ⟨i, rfl⟩
      refine ⟨(ProjectiveSpectrum.mem_closedPoints_iff_exists_projectiveOrbitMap_eq
        (H := TorusCoord k n) _).mpr ⟨b i, b.isUnimodular i, rfl⟩, fun g ↦ ?_⟩
      have hbi : b i ∈ GroupLike.weightSpace
          (⟨MonoidAlgebra.single (wt i) 1, MonoidAlgebra.isGroupLikeElem_single_one (wt i)⟩ :
            GroupLike k (TorusCoord k n)) := by
        rw [groupLikeWeightSpace_single_one]
        exact hb i
      have h := projectivePointTranslation_projectiveOrbitMap_kernelPoint g 1 (b i)
        (b.isUnimodular i)
      rw [mul_one, projectiveOrbitMap_eq_of_mem_weightSpace hbi (b.isUnimodular i)
        (AlgHom.kernelPoint g.ofConv)
        (AlgHom.kernelPoint (Bialgebra.counitAlgHom k (TorusCoord k n)))] at h
      simpa only [p, AlgHom.convOne_def, Algebra.ofId_self, AlgHom.id_comp] using h
  rw [hset, hp.encard_range]
  simp

/-- The fixed-point bound applied to the entire projective space of the diagonal torus
of `GL_(n+1)` gives at least `n + 1` points. -/
example : (n : ℕ∞) + 1 ≤ {x : ProjectiveStandard k (n + 1) | x ∈ closedPoints _ ∧
    ∀ g : WithConv (TorusCoord k (n + 1) →ₐ[k] k),
      (projectivePointTranslation (H := TorusCoord k (n + 1)) (M := Fin (n + 1) → k) g).hom x =
        x}.encard := by
  have hd : (n : WithBot ℕ∞) ≤
      topologicalKrullDim (Set.univ : Set (ProjectiveStandard k (n + 1))) := by
    rw [(Homeomorph.Set.univ _).isHomeomorph.topologicalKrullDim_eq,
      dimension_projectiveSpace]
  simpa only [Set.mem_univ, true_and] using
    add_one_le_encard_fixed_of_le_topologicalKrullDim (X := TorusChars.{u} (n + 1))
      isClosed_univ (fun _ ↦ Set.mapsTo_univ _ _) n hd

end

end Standard

section DimensionZero

variable {k X M : Type u} [Field k] [IsAlgClosed k] [CommGroup X] [Group.FG X]
  [IsMulTorsionFree X] [AddCommGroup M] [Module k M] [Module.Finite k M]
  [Comodule k (MonoidAlgebra k X) M]

/-- At dimension zero the fixed-point bound specializes to the existence of a fixed point. -/
example {Z : Set (Proj (SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k M)))}
    (hZ : IsClosed Z) (hd : topologicalKrullDim Z = 0)
    (hstable : ∀ g : WithConv (MonoidAlgebra k X →ₐ[k] k),
      Set.MapsTo (projectivePointTranslation (H := MonoidAlgebra k X) (M := M) g).hom Z Z) :
    ∃ x ∈ Z, x ∈ closedPoints _ ∧ ∀ g : WithConv (MonoidAlgebra k X →ₐ[k] k),
      (projectivePointTranslation (H := MonoidAlgebra k X) (M := M) g).hom x = x := by
  have h := add_one_le_encard_fixed_of_le_topologicalKrullDim hZ hstable 0 (by simp [hd])
  rw [Nat.cast_zero, zero_add, Set.one_le_encard_iff_nonempty] at h
  obtain ⟨x, hx, hxc, hfix⟩ := h
  exact ⟨x, hx, hxc, hfix⟩

end DimensionZero

end TauCeti.Examples.TorusFixedPoints
