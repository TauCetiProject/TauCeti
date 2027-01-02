/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.VectorStabilizer
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Fixed
import TauCeti.Algebra.AlgebraicGroup.Tangent.FiniteType
import TauCeti.Algebra.AlgebraicGroup.Tangent.Rigidity

/-!
# The centralizer of a Lie algebra element

Let `G = Spec H` be an affine group over a field `k` whose Lie algebra `𝔤` is finite-dimensional.
The centralizer `C_G(x)` of `x ∈ 𝔤` is the stabilizer of `x` under the adjoint representation:
the closed subgroup whose points fix `x` under `Ad`. Its points with values in any commutative
`k`-algebra are the points whose adjoint action fixes the constant extension of `x`, so this is
the scheme-theoretic centralizer.

The main result identifies its Lie algebra with the kernel of `ad x`
(`TauCeti.lieSubalgebra_centralizerHopfIdeal`). The proof differentiates the adjoint
representation, whose differential is the adjoint action of `𝔤` on itself. No smoothness,
connectedness or characteristic assumption is needed. For a geometrically connected group over a
field of characteristic zero, the centralizer is the whole group exactly when `x` is central in
`𝔤`.

Over a field of characteristic zero the centralizer is smooth, by Cartier's theorem, so its
dimension is `dim ker (ad x)` (`TauCeti.ringKrullDim_quotient_centralizerHopfIdeal`). By rank and
nullity, `dim G = dim C_G(x) + dim [𝔤, x]`
(`TauCeti.ringKrullDim_quotient_centralizerHopfIdeal_add_finrank_range_ad`). Since `[𝔤, x]` is the
tangent space at `x` to the adjoint orbit of `x`, this is the infinitesimal form of the orbit
dimension formula `dim (G • x) = dim G - dim C_G(x)`.

The Lie algebra `𝔤` is modelled as the dual of the augmentation cotangent space, which carries
the adjoint comodule; `Derivation.cotangentDualLieEquiv` identifies it with the counit-valued
derivations, where closed subgroups have their Lie subalgebras.

## Main declarations

* `TauCeti.centralizerHopfIdeal`: the Hopf ideal of the centralizer of `x ∈ 𝔤`.
* `TauCeti.centralizerHopfIdeal_le_ker_iff`: its algebra-valued points are the points whose
  adjoint action fixes `x`.
* `TauCeti.mem_quotientPointsSubgroup_centralizerHopfIdeal_iff`: a base-field point lies
  in the centralizer exactly when its adjoint Lie automorphism fixes `x`.
* `TauCeti.mem_quotientPointsSubgroup_centralizerHopfIdeal_iff_endOfPoint` and
  `TauCeti.mem_quotientPointsSubgroup_centralizerHopfIdeal_iff_basePointsRepresentation`: an
  algebra-valued point lies in the centralizer exactly when its adjoint action fixes `1 ⊗ x`, and
  a rational point exactly when its adjoint action fixes `x`.
* `TauCeti.mem_lieSubalgebra_centralizerHopfIdeal_iff` and
  `TauCeti.lieSubalgebra_centralizerHopfIdeal`: its Lie algebra is the kernel of `ad x`.
* `TauCeti.centralizerHopfIdeal_eq_bot_iff_mem_center`: for a geometrically connected
  group over a field of characteristic zero, the centralizer is the whole group exactly when `x` is
  central.
* `TauCeti.adjointRepresentation_mapDomain_eq_self_of_forall_lie_eq_zero`: a tangent vector that
  commutes with the image of the Lie algebra of a connected group is fixed by the image of the
  group, in characteristic zero.
* `TauCeti.ringKrullDim_quotient_centralizerHopfIdeal` and
  `TauCeti.ringKrullDim_quotient_centralizerHopfIdeal_add_finrank_range_ad`: in characteristic
  zero, `dim C_G(x) = dim ker (ad x)` and `dim G = dim C_G(x) + rank (ad x)`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 10, in particular the Lie algebra of a
  stabilizer.
* J. E. Humphreys, *Linear Algebraic Groups*, §13.
* D. H. Collingwood and W. M. McGovern, *Nilpotent Orbits in Semisimple Lie Algebras*, Van
  Nostrand Reinhold, 1993, §1.3, for centralizers of elements of `𝔤`.
-/

public section

open CategoryTheory WithConv
open scoped TensorProduct

namespace TauCeti

universe u

section Basic

variable {k : Type u} [Field k] (H : Type u) [CommRing H] [HopfAlgebra k H]
  [Module.Finite k (Bialgebra.CotangentSpace k H)]

attribute [local instance] Derivation.adjointComodule

/-- The Hopf ideal of the centralizer of an element `x` of the Lie algebra, the stabilizer of `x`
under the adjoint representation. Contravariantly, it cuts out the closed subgroup of `Spec H`
fixing `x` under `Ad`. -/
noncomputable def centralizerHopfIdeal (x : Module.Dual k (Bialgebra.CotangentSpace k H)) :
    HopfIdeal k H :=
  Comodule.stabilizerHopfIdeal k H x

/-- The centralizer of `x` is the stabilizer of `x` under the adjoint comodule. Rewriting with this
transfers the defining equations and universal property of `Comodule.stabilizerHopfIdeal`. -/
theorem centralizerHopfIdeal_def (x : Module.Dual k (Bialgebra.CotangentSpace k H)) :
    centralizerHopfIdeal H x = Comodule.stabilizerHopfIdeal k H x :=
  (rfl)

variable {H}

/-- An algebra-valued point lies in the centralizer of `x` exactly when its adjoint action fixes
the constant extension of `x`. The value algebra may be nonreduced. -/
theorem centralizerHopfIdeal_le_ker_iff (x : Module.Dual k (Bialgebra.CotangentSpace k H))
    {A : Type u} [CommRing A] [Algebra k A] (g : WithConv (H →ₐ[k] A)) :
    (centralizerHopfIdeal H x).toIdeal ≤ RingHom.ker (g.ofConv : H →+* A) ↔
      Derivation.adDerivation A (Derivation.pointInCounitAlgebra A g)
          (Derivation.mapValue (Algebra.ofId k A)
            (Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k) x)) =
        Derivation.mapValue (Algebra.ofId k A)
          (Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k) x) := by
  rw [centralizerHopfIdeal_def, Comodule.stabilizerHopfIdeal_le_ker_iff,
    ← (Derivation.tangentScalarExtensionEquiv (R := k) (A := H) (B := A)).injective.eq_iff,
    Derivation.tangentScalarExtensionEquiv_adjointComodule_endOfPoint (CommAlgCat.of k A) g,
    Derivation.tangentScalarExtensionEquiv_tmul, one_smul]

/-- A base-field point lies in the centralizer exactly when its adjoint Lie automorphism,
transported through the cotangent-dual identification, fixes `x`. -/
theorem mem_quotientPointsSubgroup_centralizerHopfIdeal_iff
    (x : Module.Dual k (Bialgebra.CotangentSpace k H))
    (g : HopfAlgebra.points (H := H) (CommAlgCat.of k k)) :
    g ∈ CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of k H)
        (centralizerHopfIdeal H x) (CommAlgCat.of k k) ↔
      (Derivation.cotangentDualLieEquiv (R := k) (H := H)).symm
        (Derivation.adDerivationLieEquiv k
          (Derivation.pointInCounitAlgebra (CommAlgCat.of k k) g)
          (Derivation.cotangentDualLieEquiv (R := k) (H := H) x)) = x := by
  rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
  have hker : (∀ y ∈ centralizerHopfIdeal H x, g.ofConv y = 0) ↔
      (centralizerHopfIdeal H x).toIdeal ≤ RingHom.ker (g.ofConv : H →+* k) := by
    simp only [IsMemLE.le_iff_mem_imp_mem, HopfIdeal.mem_toIdeal, RingHom.mem_ker,
      RingHom.coe_coe]
  rw [hker, centralizerHopfIdeal_le_ker_iff,
    ← (Derivation.cotangentDualLieEquiv (R := k) (H := H)).injective.eq_iff]
  simp only [LieEquiv.coe_coe, LieEquiv.apply_symm_apply,
    Derivation.adDerivationLieEquiv_apply,
    Algebra.ofId_self, Derivation.mapValue_id, LinearMap.id_apply,
    Derivation.cotangentDualLieEquiv_apply]

/-- An algebra-valued point lies in the centralizer of `x` exactly when its adjoint action fixes
the constant extension `1 ⊗ x`. The value algebra may be nonreduced. -/
theorem mem_quotientPointsSubgroup_centralizerHopfIdeal_iff_endOfPoint
    (x : Module.Dual k (Bialgebra.CotangentSpace k H))
    {A : Type*} [CommRing A] [Algebra k A] (g : WithConv (H →ₐ[k] A)) :
    g ∈ CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of k H)
        (centralizerHopfIdeal H x) (CommAlgCat.of k A) ↔
      Comodule.endOfPoint (Module.Dual k (Bialgebra.CotangentSpace k H)) g.ofConv (1 ⊗ₜ[k] x) =
        1 ⊗ₜ[k] x :=
  Comodule.mem_quotientPointsSubgroup_stabilizerHopfIdeal_iff_endOfPoint x g

/-- A rational point lies in the centralizer of `x` exactly when its adjoint action fixes `x`. -/
theorem mem_quotientPointsSubgroup_centralizerHopfIdeal_iff_basePointsRepresentation
    (x : Module.Dual k (Bialgebra.CotangentSpace k H)) (g : WithConv (H →ₐ[k] k)) :
    g ∈ CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of k H)
        (centralizerHopfIdeal H x) (CommAlgCat.of k k) ↔
      Comodule.basePointsRepresentation (Module.Dual k (Bialgebra.CotangentSpace k H)) g x = x :=
  Comodule.mem_quotientPointsSubgroup_stabilizerHopfIdeal_iff x g

/-- An algebra-valued point centralizes `x` precisely when its adjoint action fixes `1 ⊗ x`.
This criterion retains the equations over nonreduced coefficient algebras. -/
theorem centralizerHopfIdeal_le_ker_iff_adjointAction
    (x : Module.Dual k (Bialgebra.CotangentSpace k H))
    (A : CommAlgCat.{u} k) (g : WithConv (H →ₐ[k] A)) :
    (centralizerHopfIdeal H x).toIdeal ≤ RingHom.ker (g.ofConv : H →+* A) ↔
      (Derivation.adjointAction A g).val (1 ⊗ₜ[k] x) = 1 ⊗ₜ[k] x := by
  rw [Derivation.hom_adjointAction,
    ← Derivation.adjointComodule_endOfPoint_eq_adjointActionHom,
    ← mem_quotientPointsSubgroup_centralizerHopfIdeal_iff_endOfPoint,
    CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
  simp only [IsMemLE.le_iff_mem_imp_mem, HopfIdeal.mem_toIdeal, RingHom.mem_ker, RingHom.coe_coe]

/-- The centralizer of `x` is the whole group exactly when `x` is fixed by the adjoint
coaction. -/
theorem centralizerHopfIdeal_eq_bot_iff (x : Module.Dual k (Bialgebra.CotangentSpace k H)) :
    centralizerHopfIdeal H x = ⊥ ↔ Comodule.coact (R := k) (C := H) x = x ⊗ₜ[k] (1 : H) :=
  Comodule.stabilizerHopfIdeal_eq_bot_iff x

/-- The centralizer of `0` is the whole group. -/
@[simp]
theorem centralizerHopfIdeal_zero :
    centralizerHopfIdeal H (0 : Module.Dual k (Bialgebra.CotangentSpace k H)) = ⊥ :=
  Comodule.stabilizerHopfIdeal_zero

/-- A tangent vector lies in the Lie algebra of the centralizer of `x` exactly when it commutes
with `x`. -/
theorem mem_lieSubalgebra_centralizerHopfIdeal_iff
    (x : Module.Dual k (Bialgebra.CotangentSpace k H))
    (d : Derivation k H (Bialgebra.CounitAlgebra k H k)) :
    d ∈ (centralizerHopfIdeal H x).lieSubalgebra (B := k) ↔
      ⁅Derivation.cotangentDualLieEquiv (R := k) (H := H) x, d⁆ = 0 := by
  rw [centralizerHopfIdeal_def, Comodule.mem_lieSubalgebra_stabilizerHopfIdeal_iff,
    Derivation.differential_adjointComodule, ← lie_skew, neg_eq_zero]
  -- Transport `⁅x, e.symm d⁆ = 0` along the Lie algebra isomorphism `e`.
  rw [← (Derivation.cotangentDualLieEquiv (R := k) (H := H)).injective.eq_iff]
  simp

/-- **The Lie algebra of a centralizer.** The Lie algebra of the centralizer of `x` is the kernel
of `ad x`. -/
theorem lieSubalgebra_centralizerHopfIdeal (x : Module.Dual k (Bialgebra.CotangentSpace k H)) :
    ((centralizerHopfIdeal H x).lieSubalgebra (B := k)).toSubmodule =
      LinearMap.ker (LieAlgebra.ad k (Derivation k H (Bialgebra.CounitAlgebra k H k))
        (Derivation.cotangentDualLieEquiv (R := k) (H := H) x)) := by
  ext d
  rw [LieSubalgebra.mem_toSubmodule, mem_lieSubalgebra_centralizerHopfIdeal_iff,
    LinearMap.mem_ker, LieAlgebra.ad_apply]

/-- An element of the Lie algebra lies in the Lie algebra of its own centralizer. -/
theorem cotangentDualLieEquiv_mem_lieSubalgebra_centralizerHopfIdeal
    (x : Module.Dual k (Bialgebra.CotangentSpace k H)) :
    Derivation.cotangentDualLieEquiv (R := k) (H := H) x ∈
      (centralizerHopfIdeal H x).lieSubalgebra (B := k) :=
  (mem_lieSubalgebra_centralizerHopfIdeal_iff x _).mpr (lie_self _)

end Basic

section Connected

/-- For a geometrically connected affine group over a field of characteristic zero, the centralizer
of `x` is the whole group exactly when `x` is central in the Lie algebra. -/
theorem centralizerHopfIdeal_eq_bot_iff_mem_center {k : Type u} [Field k] [CharZero k]
    {H : FiniteTypeCommHopfAlgCat.{u, u} k}
    (hH : geometricallyConnectedCommHopfAlgProperty k H.obj)
    (x : Module.Dual k (Bialgebra.CotangentSpace k H)) :
    centralizerHopfIdeal H x = ⊥ ↔
      x ∈ LieAlgebra.center k (Module.Dual k (Bialgebra.CotangentSpace k H)) := by
  rw [centralizerHopfIdeal_eq_bot_iff,
    FiniteTypeCommHopfAlgCat.coact_adjointComodule_eq_tmul_one_iff_mem_center hH]

/-- **A tangent vector that commutes with the image of a connected group is fixed by it.** Let
`G' → G` be a homomorphism of affine groups over a field of characteristic zero, with `G'`
geometrically connected and of finite type, and with a finite-dimensional cotangent space of `G` at
the identity. If a tangent vector `d` of `G` commutes with the image of `Lie G'`,
then the adjoint action of the image of every rational point of `G'` fixes `d`. -/
theorem adjointRepresentation_mapDomain_eq_self_of_forall_lie_eq_zero {k : Type u} [Field k]
    [CharZero k] {H K : _root_.CommHopfAlgCat.{u} k}
    [Module.Finite k (Bialgebra.CotangentSpace k H)] [Algebra.FiniteType k K]
    (hK : geometricallyConnectedCommHopfAlgProperty k K) (f : H ⟶ K)
    {d : Derivation k H (Bialgebra.CounitAlgebra k H k)}
    (hd : ∀ y, ⁅d, derivationComp (B := k) f.hom y⁆ = 0) (g : WithConv (K →ₐ[k] k)) :
    Derivation.adjointRepresentation k H k (BialgHom.mapDomain f.hom g) d = d := by
  let _ := Derivation.adjointComodule (R := k) (H := H)
  obtain ⟨x, rfl⟩ := (Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k)).surjective d
  -- The homomorphism factors through the centralizer of `d`, by the criterion on Lie algebras.
  obtain ⟨f', rfl⟩ := (HopfIdeal.exists_mkQuotient_comp_eq_iff_range_derivationCompLieHom_le hK
    (centralizerHopfIdeal H x) f).mpr <| by
      intro z hz
      obtain ⟨y, rfl⟩ := (LieHom.mem_range _ _).mp hz
      rw [mem_lieSubalgebra_centralizerHopfIdeal_iff, derivationCompLieHom_apply,
        Derivation.cotangentDualLieEquiv_apply]
      exact hd y
  rw [← Derivation.cotangentLinearEquiv_basePointsRepresentation]
  refine congrArg _ ((mem_quotientPointsSubgroup_centralizerHopfIdeal_iff_basePointsRepresentation
    x _).mp ((CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).mpr fun y hy ↦ ?_))
  have hy' := (CommHopfAlgCat.mkQuotient_eq_zero_iff H (centralizerHopfIdeal H x) y).mpr hy
  rw [BialgHom.mapDomain_apply_apply, CommHopfAlgCat.hom_comp, BialgHom.comp_apply, hy', map_zero,
    map_zero]

end Connected

section CharZero

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H]

attribute [local instance] Derivation.adjointComodule
attribute [local instance 100] LieRing.ofAssociativeRing

omit [CharZero k] in
/-- The differentiated adjoint representation, applied to `x`, is `-ad x` read through the
identification of tangent vectors with the cotangent dual. -/
private theorem differential_adjointComodule_flip
    (x : Module.Dual k (Bialgebra.CotangentSpace k H)) :
    (Comodule.differential (R := k) (H := H)
        (M := Module.Dual k (Bialgebra.CotangentSpace k H))).toLinearMap.flip x =
      -(LieAlgebra.ad k (Module.Dual k (Bialgebra.CotangentSpace k H)) x ∘ₗ
        (Derivation.cotangentDualLieEquiv (R := k) (H := H)).symm.toLinearEquiv.toLinearMap) := by
  refine LinearMap.ext fun d ↦ ?_
  rw [LinearMap.flip_apply, LieHom.coe_toLinearMap, Derivation.differential_adjointComodule,
    ← lie_skew]
  simp

/-- **The dimension of a centralizer.** Over a field of characteristic zero, the centralizer
`C_G(x)` of an element `x` of the Lie algebra of a finite-type affine group `G` has dimension
`dim ker (ad x)`. -/
theorem ringKrullDim_quotient_centralizerHopfIdeal
    (x : Module.Dual k (Bialgebra.CotangentSpace k H)) :
    ringKrullDim (H ⧸ (centralizerHopfIdeal H x).toIdeal) =
      Module.finrank k
        (LinearMap.ker (LieAlgebra.ad k (Module.Dual k (Bialgebra.CotangentSpace k H)) x)) := by
  rw [centralizerHopfIdeal_def, Comodule.ringKrullDim_quotient_stabilizerHopfIdeal,
    differential_adjointComodule_flip, LinearMap.ker_neg, LinearMap.ker_comp,
    Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq]

/-- **The dimension of a centralizer and of `[𝔤, x]`.** Over a field of characteristic zero, the
dimension of a finite-type affine group `G` is the dimension of the centralizer `C_G(x)` of an
element `x` of its Lie algebra `𝔤` plus the rank of `ad x`, the dimension of `[𝔤, x]`. -/
theorem ringKrullDim_quotient_centralizerHopfIdeal_add_finrank_range_ad
    (x : Module.Dual k (Bialgebra.CotangentSpace k H)) :
    ringKrullDim (H ⧸ (centralizerHopfIdeal H x).toIdeal) +
        Module.finrank k
          (LinearMap.range (LieAlgebra.ad k (Module.Dual k (Bialgebra.CotangentSpace k H)) x)) =
      ringKrullDim H := by
  rw [centralizerHopfIdeal_def,
    ← Comodule.ringKrullDim_quotient_stabilizerHopfIdeal_add_finrank_range (k := k) (H := H) x,
    differential_adjointComodule_flip, LinearMap.range_neg,
    LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)]

end CharZero

end TauCeti
