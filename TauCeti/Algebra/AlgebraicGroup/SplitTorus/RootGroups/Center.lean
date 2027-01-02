/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Base
public import TauCeti.Algebra.AlgebraicGroup.Center.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Basic
public import TauCeti.Algebra.AlgebraicGroup.Torus.Basic
import TauCeti.Algebra.AlgebraicGroup.Connected.BaseChange
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.Adjoint
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.ClosedSubgroup
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Functoriality
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.SmoothConnected
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Centralizer
import TauCeti.Algebra.AlgebraicGroup.Hopf.KernelPoints
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Cocharacter
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Centralizer
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.WeightSpace
import TauCeti.Algebra.AlgebraicGroup.Torus.CharacterLattice.Characterization
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Augmentation
import TauCeti.Algebra.Group.Equiv.Pow
import TauCeti.LinearAlgebra.RootSystem.Base.SpanInt
import TauCeti.RingTheory.Spectrum.Prime.TensorProduct

/-!
# The centre of a split group over a commutative ring

Let `G = Spec H` be an affine group of finite type over a commutative ring `R`, with projective
cotangent space and connected geometric fibres, and let `T = D(X)` be a split maximal torus with a
system of root groups for a root datum `P` with root lattice `ℤΦ ⊆ X`. For example, `G` may be a
split reductive group over `ℤ`. This file shows that the centre of `G` is the intersection of the
kernels of the roots, which is the diagonalizable group `D(X ⧸ ℤΦ)`. In particular the centre is of
multiplicative type. Its points over an `R`-algebra `A` are the homomorphisms `X ⧸ ℤΦ → Aˣ`.

Here a point of `G` over `A` is central if it commutes with all points of `G` over all `A`-algebras
(`TauCeti.HopfAlgebra.IsCentralPoint`). If `H` is projective over `R`, then the centre is a closed
subgroup of `G`, with ideal `TauCeti.CommHopfAlgCat.centerDefiningIdeal H`. In general we show that
a closed subgroup of `G` is central exactly when it is contained in `D(X ⧸ ℤΦ)`.

## Proof

If a point `t` of the torus is central, it commutes with the points `x_i(1)` of the root groups.
Since `t x_i(1) t⁻¹ = x_i(α_i(t))`, every root is trivial at `t`. Conversely, `D(X ⧸ ℤΦ)` acts
trivially on `Lie G`, whose nontrivial weights are roots, so it is central by
`BialgHom.isCentralPoint_iff_nontrivialAdjointWeights_eq_empty_of_forall_residueField`. Finally, a
central point centralizes every cocharacter of `T`. The centralizer of a regular cocharacter is `T`,
so the central points lie in `T`.

## Main definitions

* `TauCeti.SplitMaximalTorus.rootKernelMap`: the restriction of functions from `G` to the
  intersection `D(X ⧸ ℤΦ)` of the kernels of the roots.
* `TauCeti.SplitMaximalTorus.RootGroups.centerPointsMulEquiv`: the central `A`-points of `G` are the
  homomorphisms `X ⧸ ℤΦ → Aˣ`.
* `TauCeti.SplitMaximalTorus.RootGroups.centerCoordinateBialgEquiv`: the coordinate ring of the
  centre is the group algebra of `X ⧸ ℤΦ`.

## Main results

In the namespace `TauCeti.SplitMaximalTorus.RootGroups`:

* `isCentralPoint_mapDomain_iff`: a point of the torus is central exactly when every root takes the
  value `1` at it. It suffices to consider the simple roots
  (`isCentralPoint_mapDomain_iff_forall_mem_support`).
* `mem_range_mapDomain_of_isCentralPoint`: the central points lie in the torus.
* `range_mapDomain_rootKernelMap`, `isCentral_iff_kerOfSurjective_rootKernelMap_le`,
  `kerOfSurjective_rootKernelMap`: **the centre is the intersection of the kernels of the roots**,
  on points, as the largest central closed subgroup, and as a closed subgroup scheme.
* `definingIdeal_le_centerDefiningIdeal`: the centre is contained in the torus.
* `moduleFinite_centerCoordinate_iff`, `centerDefiningIdeal_eq_augmentation_iff`: the centre is
  finite exactly when `X ⧸ ℤΦ` is finite, and trivial exactly when the roots generate `X`.
* `torusCommHopfAlgProperty_quotient_centerDefiningIdeal_iff`,
  `smooth_quotient_centerDefiningIdeal_iff`: over a field of exponential characteristic `p`, the
  centre is a torus exactly when `X ⧸ ℤΦ` is torsion-free, and smooth exactly when `X ⧸ ℤΦ` has no
  `p`-torsion. So the centre `μ_p` of `SL_p` is not smooth in characteristic `p`.

## References

* B. Conrad, *Reductive group schemes*, §3.3.
* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXII, §4.1.
* J. S. Milne, *Algebraic Groups* (2017), Chapter 21.
-/

public section

open CategoryTheory WithConv
open scoped TensorProduct

universe u v w

namespace TauCeti.SplitMaximalTorus

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H] {r : ℕ}
  {ι : Type v} {Y : Type w} [AddCommGroup Y]

/-! ### The intersection of the kernels of the roots -/

section RootKernel

variable (T : SplitMaximalTorus R H r) (P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y)

/-- The restriction of functions from `G` to the closed subgroup `D(X ⧸ ℤΦ)` of the torus
`T = D(X)`, the intersection of the kernels of the roots of `P`. -/
noncomputable def rootKernelMap :
    H →ₐc[R] MonoidAlgebra R (Multiplicative ((ULift.{u} (Fin r) →₀ ℤ) ⧸ P.rootSpan ℤ)) :=
  (MonoidAlgebra.mapDomainBialgHom R (P.rootSpan ℤ).mkQ.toAddMonoidHom.toMultiplicative).comp
    T.coordinateMap.hom

/-- The definition of `rootKernelMap`: restrict to the torus, then to the subgroup. -/
theorem rootKernelMap_def : T.rootKernelMap P =
    (MonoidAlgebra.mapDomainBialgHom R (P.rootSpan ℤ).mkQ.toAddMonoidHom.toMultiplicative).comp
      T.coordinateMap.hom :=
  (rfl)

private theorem toMultiplicative_mkQ_surjective :
    Function.Surjective (P.rootSpan ℤ).mkQ.toAddMonoidHom.toMultiplicative := by
  rw [AddMonoidHom.coe_toMultiplicative, Equiv.comp_surjective, Equiv.surjective_comp]
  exact Submodule.mkQ_surjective _

/-- The intersection of the kernels of the roots is a closed subgroup of `G`. -/
theorem rootKernelMap_surjective : Function.Surjective (T.rootKernelMap P) := by
  rw [rootKernelMap, BialgHom.coe_comp]
  exact (MonoidAlgebra.mapDomainBialgHom_surjective_of_surjective R
    (toMultiplicative_mkQ_surjective P)).comp T.surjective

/-- The intersection of the kernels of the roots commutes with base change. -/
theorem rootKernelMap_baseChange (S : Type u) [CommRing S] [Algebra R S] :
    (T.baseChange S).rootKernelMap P = (T.rootKernelMap P).monoidAlgebraBaseChange S := by
  rw [rootKernelMap_def, rootKernelMap_def, hom_baseChange_coordinateMap,
    BialgHom.monoidAlgebraBaseChange_mapDomainBialgHom_comp]

/-- A homomorphism on the characters kills the root lattice exactly when it kills the roots. -/
private theorem ker_toMultiplicative_mkQ_le_ker_iff {G : Type*} [CommGroup G]
    (t : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* G) :
    (P.rootSpan ℤ).mkQ.toAddMonoidHom.toMultiplicative.ker ≤ t.ker ↔
      ∀ i, t (.ofAdd (P.root i)) = 1 := by
  have h : P.rootSpan ℤ ≤ LinearMap.ker t.toAdditiveRight.toIntLinearMap ↔
      ∀ i, t (.ofAdd (P.root i)) = 1 := by
    rw [RootPairing.rootSpan, Submodule.span_le, Set.range_subset_iff]
    simp
  rw [← h, IsMemLE.le_iff_mem_imp_mem, IsMemLE.le_iff_mem_imp_mem, Multiplicative.forall]
  exact forall_congr' fun x ↦ imp_congr (by simp) (by rw [LinearMap.mem_ker]; simp)

end RootKernel

namespace RootGroups

section CommRing

variable {T : SplitMaximalTorus R H r} {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y}
  (D : T.RootGroups P) {A : Type*} [CommRing A] [Algebra R A]
  {t : WithConv (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) →ₐ[R] A)}

/-! ### The central points -/

include D in
/-- **The roots are trivial at a central point of the torus.** The group `G` need not have connected
fibres. For the converse see `isCentralPoint_mapDomain_iff`. -/
theorem charOfPoint_root_eq_one_of_isCentralPoint
    (ht : HopfAlgebra.IsCentralPoint (T.coordinateMap.hom.mapDomain t)) (i : ι) :
    DiagonalizableGroup.charOfPoint t.ofConv (.ofAdd (P.root i)) = 1 := by
  -- The point `t` commutes with `x_i(1)`, and `t x_i(1) = x_i(α_i(t)) t`.
  have h := D.mapDomain_mul_rootPoints i t 1
  rw [(ht.commute _).eq, mul_right_cancel_iff, (D.rootPoints_injective i).eq_iff, mul_one] at h
  ext
  simpa using (Multiplicative.ofAdd.injective h).symm

variable [Module.Projective R (Bialgebra.CotangentSpace R H)]
  (hconn : ∀ (E : Type u) [Field E] [IsAlgClosed E] [Algebra R E],
    ConnectedSpace (PrimeSpectrum (E ⊗[R] H)))

include hconn in
omit [Algebra.FiniteType R H] [Module.Projective R (Bialgebra.CotangentSpace R H)] in
/-- A fibre of `G` is connected, because its geometric fibre is. -/
private theorem connectedSpace_residueField (p : PrimeSpectrum R) :
    ConnectedSpace (PrimeSpectrum (p.asIdeal.ResidueField ⊗[R] H)) := by
  let κ := p.asIdeal.ResidueField
  let K := AlgebraicClosure κ
  exact ((geometricallyConnectedCommHopfAlgProperty_iff_connectedSpace_baseChange κ K
    (CommHopfAlgCat.of κ (κ ⊗[R] H))).mpr
      (PrimeSpectrum.connectedSpace_tensorProduct_tensorProduct_iff.mpr (hconn K))).connectedSpace

include D hconn

/-- **The central points of the torus.** Let `G` be an affine group of finite type over `R` with
projective cotangent space and connected geometric fibres, with a system of root groups for a split
maximal torus `T`. A point of `T` over an `R`-algebra is central in `G` exactly when every root
takes the value `1` at it. -/
theorem isCentralPoint_mapDomain_iff :
    HopfAlgebra.IsCentralPoint (T.coordinateMap.hom.mapDomain t) ↔
      ∀ i, DiagonalizableGroup.charOfPoint t.ofConv (.ofAdd (P.root i)) = 1 := by
  refine ⟨D.charOfPoint_root_eq_one_of_isCentralPoint, fun h ↦
    BialgHom.isCentralPoint_mapDomain_of_forall_charOfPoint_eq_one
      (connectedSpace_residueField hconn) _ fun x hx ↦ ?_⟩
  obtain ⟨i, rfl⟩ := D.nontrivialAdjointWeights_subset_range_root hx
  exact h i

/-- **A point of the torus is central exactly when every simple root takes the value `1` at it.**
The case of all roots is `isCentralPoint_mapDomain_iff`. -/
theorem isCentralPoint_mapDomain_iff_forall_mem_support (b : P.Base) :
    HopfAlgebra.IsCentralPoint (T.coordinateMap.hom.mapDomain t) ↔
      ∀ i ∈ b.support, DiagonalizableGroup.charOfPoint t.ofConv (.ofAdd (P.root i)) = 1 :=
  (D.isCentralPoint_mapDomain_iff hconn).trans
    ⟨fun h i _ ↦ h i, fun h ↦ b.apply_ofAdd_root_eq_one h⟩

/-- **The central points lie in the torus.** Let `G` be an affine group of finite type over `R` with
projective cotangent space and connected geometric fibres, with a system of root groups for a split
maximal torus `T`. Every central point of `G` over an `R`-algebra is a point of `T`. -/
theorem mem_range_mapDomain_of_isCentralPoint {g : WithConv (H →ₐ[R] A)}
    (hg : HopfAlgebra.IsCentralPoint g) : g ∈ (T.coordinateMap.hom.mapDomain (A := A)).range := by
  cases subsingleton_or_nontrivial R
  · have : Subsingleton A := Algebra.subsingleton R A
    exact ⟨1, ofConv_injective (AlgHom.ext fun _ ↦ Subsingleton.elim _ _)⟩
  have := D.finite_index
  -- The centralizer of a regular cocharacter is `T`, and it contains the central points.
  obtain ⟨ψ, hψ⟩ := SplitTorus.exists_forall_pairing_ne_zero
    (Set.finite_range fun i ↦ Multiplicative.ofAdd (P.root i))
    (by rintro ⟨i, hi⟩; exact P.ne_zero i (ofAdd_eq_one.mp hi))
  have hlevi := D.leviDefiningHopfIdeal_cocharacter_eq_definingIdeal_of_forall_connectedSpace hconn
    (ψ := ψ) fun i ↦ hψ _ ⟨i, rfl⟩
  rw [← HopfIdeal.quotientPointsSubgroup_kerOfSurjective_eq_range _ T.surjective (.of R A),
    ← T.definingIdeal_eq_kerOfSurjective, ← hlevi,
    Cocharacter.quotientPointsSubgroup_leviDefiningHopfIdeal]
  exact (T.coordinateMap.hom.cocharacter ψ).mem_levi_of_isCentralPoint hg

/-- **The centre is the intersection of the kernels of the roots, on points.** Let `G` be an affine
group of finite type over `R` with projective cotangent space and connected geometric fibres, with a
system of root groups for a split maximal torus `T = D(X)`. For every `R`-algebra `A`, the central
`A`-points of `G` are the points of `D(X ⧸ ℤΦ)`. -/
theorem range_mapDomain_rootKernelMap (A : Type*) [CommRing A] [Algebra R A] :
    -- Unification does not find the group structure of the source on its own.
    MonoidHom.range (G := WithConv (MonoidAlgebra R (Multiplicative
        ((ULift.{u} (Fin r) →₀ ℤ) ⧸ P.rootSpan ℤ)) →ₐ[R] A))
      ((T.rootKernelMap P).mapDomain (A := A)) = HopfAlgebra.center R H A := by
  have key (t : WithConv (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) →ₐ[R] A)) :
      t ∈ (DiagonalizableGroup.pointsMap (A := A)
          (P.rootSpan ℤ).mkQ.toAddMonoidHom.toMultiplicative).range ↔
        HopfAlgebra.IsCentralPoint (T.coordinateMap.hom.mapDomain t) := by
    rw [DiagonalizableGroup.mem_range_pointsMap_iff (toMultiplicative_mkQ_surjective P),
      ker_toMultiplicative_mkQ_le_ker_iff, D.isCentralPoint_mapDomain_iff hconn]
  have hcomp : (T.rootKernelMap P).mapDomain (A := A) = T.coordinateMap.hom.mapDomain.comp
      (DiagonalizableGroup.pointsMap (P.rootSpan ℤ).mkQ.toAddMonoidHom.toMultiplicative) := by
    rw [rootKernelMap_def, BialgHom.mapDomain_comp, ← DiagonalizableGroup.pointsMap]
  ext g
  rw [HopfAlgebra.mem_center, hcomp]
  constructor
  · rintro ⟨s, rfl⟩
    exact (key _).mp ⟨s, rfl⟩
  · intro hg
    obtain ⟨t, rfl⟩ := D.mem_range_mapDomain_of_isCentralPoint hconn hg
    obtain ⟨s, rfl⟩ := (key t).mpr hg
    exact ⟨s, rfl⟩

/-- **The points of the centre.** The central `A`-points of `G` are the homomorphisms
`X ⧸ ℤΦ → Aˣ`. The point attached to `χ` is computed in the torus by
`coe_centerPointsMulEquiv_apply`, and the isomorphism is natural in `A` by
`mapValue_centerPointsMulEquiv`. -/
noncomputable def centerPointsMulEquiv (A : Type*) [CommRing A] [Algebra R A] :
    (Multiplicative ((ULift.{u} (Fin r) →₀ ℤ) ⧸ P.rootSpan ℤ) →* Aˣ) ≃*
      HopfAlgebra.center R H A :=
  (DiagonalizableGroup.pointsMulEquiv (R := R)).symm.trans <|
    (MonoidHom.ofInjective <| BialgHom.mapDomain_injective_of_surjective _
      (T.rootKernelMap_surjective P)).trans <|
        MulEquiv.subgroupCongr (D.range_mapDomain_rootKernelMap hconn A)

/-- The central point attached to `χ : X ⧸ ℤΦ → Aˣ` is the point of the torus given by `χ` on the
classes of characters. -/
@[simp]
theorem coe_centerPointsMulEquiv_apply
    (χ : Multiplicative ((ULift.{u} (Fin r) →₀ ℤ) ⧸ P.rootSpan ℤ) →* Aˣ) :
    (D.centerPointsMulEquiv hconn A χ : WithConv (H →ₐ[R] A)) =
      T.coordinateMap.hom.mapDomain (DiagonalizableGroup.pointsMulEquiv.symm
        (χ.comp (P.rootSpan ℤ).mkQ.toAddMonoidHom.toMultiplicative)) := by
  rw [centerPointsMulEquiv, MulEquiv.trans_apply, MulEquiv.trans_apply,
    MulEquiv.subgroupCongr_apply, MonoidHom.ofInjective_apply, rootKernelMap_def,
    BialgHom.mapDomain_comp, MonoidHom.comp_apply, ← DiagonalizableGroup.pointsMap,
    DiagonalizableGroup.pointsMap_pointsMulEquiv_symm_apply]

/-- The homomorphism `X ⧸ ℤΦ → Aˣ` attached to a central point `t` of the torus sends the class of a
character to its value at `t`. Every central point is of this form, by
`mem_range_mapDomain_of_isCentralPoint`. -/
theorem centerPointsMulEquiv_symm_apply_mk
    (ht : T.coordinateMap.hom.mapDomain t ∈ HopfAlgebra.center R H A)
    (x : ULift.{u} (Fin r) →₀ ℤ) :
    (D.centerPointsMulEquiv hconn A).symm ⟨T.coordinateMap.hom.mapDomain t, ht⟩
        (.ofAdd (Submodule.Quotient.mk x)) =
      DiagonalizableGroup.charOfPoint t.ofConv (.ofAdd x) := by
  obtain ⟨χ, hχ⟩ := (D.centerPointsMulEquiv hconn A).surjective ⟨_, ht⟩
  have h := congrArg Subtype.val hχ
  rw [coe_centerPointsMulEquiv_apply] at h
  rw [← hχ, MulEquiv.symm_apply_apply,
    ← BialgHom.mapDomain_injective_of_surjective _ T.surjective h]
  simp

/-- The parametrization of the central points is natural in the `R`-algebra. -/
theorem mapValue_centerPointsMulEquiv {A' : Type*} [CommRing A'] [Algebra R A'] (f : A →ₐ[R] A')
    (χ : Multiplicative ((ULift.{u} (Fin r) →₀ ℤ) ⧸ P.rootSpan ℤ) →* Aˣ) :
    f.mapValue (D.centerPointsMulEquiv hconn A χ : WithConv (H →ₐ[R] A)) =
      D.centerPointsMulEquiv hconn A' ((Units.map f.toMonoidHom).comp χ) := by
  rw [coe_centerPointsMulEquiv_apply, coe_centerPointsMulEquiv_apply,
    ← BialgHom.mapDomain_mapValue_apply]
  refine congrArg _ (DiagonalizableGroup.pointsMulEquiv.injective ?_)
  rw [DiagonalizableGroup.pointsMulEquiv_mapValue]
  simp [MonoidHom.comp_assoc]

/-- If the roots generate the character lattice, then `G` has no nontrivial central points. -/
theorem center_eq_bot_of_rootSpan_eq_top (hP : P.rootSpan ℤ = ⊤) (A : Type*) [CommRing A]
    [Algebra R A] : HopfAlgebra.center R H A = ⊥ := by
  have : Subsingleton ((ULift.{u} (Fin r) →₀ ℤ) ⧸ P.rootSpan ℤ) :=
    Submodule.Quotient.subsingleton_iff.mpr hP
  have : Subsingleton (HopfAlgebra.center R H A) :=
    (D.centerPointsMulEquiv hconn A).symm.injective.subsingleton
  exact Subgroup.eq_bot_of_subsingleton _

/-! ### The centre as a closed subgroup -/

/-- **The largest central closed subgroup is the intersection of the kernels of the roots.** A
closed subgroup of `G` is central exactly when it is contained in `D(X ⧸ ℤΦ)`. The coordinate ring
of `G` need not be projective over `R`. If it is, see `kerOfSurjective_rootKernelMap`. -/
theorem isCentral_iff_kerOfSurjective_rootKernelMap_le {J : HopfIdeal R H} :
    J.IsCentral ↔
      HopfIdeal.kerOfSurjective (T.rootKernelMap P) (T.rootKernelMap_surjective P) ≤ J := by
  rw [CommHopfAlgCat.isCentral_iff_forall_isCentralPoint,
    HopfIdeal.le_iff_forall_quotientPointsSubgroup_le]
  refine forall_congr' fun A ↦ ?_
  rw [HopfIdeal.quotientPointsSubgroup_kerOfSurjective_eq_range,
    D.range_mapDomain_rootKernelMap hconn A, IsMemLE.le_iff_mem_imp_mem]
  simp only [HopfAlgebra.mem_center]

/-- **Central closed subgroups lie in the torus.** Over a field this is
`TauCeti.SplitMaximalTorus.RootGroups.definingIdeal_le_of_isCentral`. -/
theorem definingIdeal_le_of_isCentral_of_forall_connectedSpace {J : HopfIdeal R H}
    (hJ : J.IsCentral) : T.definingIdeal ≤ J := by
  refine le_trans (fun x hx ↦ ?_) ((D.isCentral_iff_kerOfSurjective_rootKernelMap_le hconn).mp hJ)
  rw [mem_definingIdeal] at hx
  rw [HopfIdeal.mem_kerOfSurjective, rootKernelMap_def, BialgHom.comp_apply, hx, map_zero]

section Projective

variable [Module.Projective R H]

/-- **The centre is the intersection of the kernels of the roots**, as a closed subgroup scheme. Let
`G` be an affine group of finite type over `R` with projective coordinate ring, projective cotangent
space and connected geometric fibres, with a system of root groups for a split maximal torus
`T = D(X)`. Then the centre of `G` is `D(X ⧸ ℤΦ)`. -/
theorem kerOfSurjective_rootKernelMap :
    HopfIdeal.kerOfSurjective (T.rootKernelMap P) (T.rootKernelMap_surjective P) =
      CommHopfAlgCat.centerDefiningIdeal H :=
  le_antisymm
    ((D.isCentral_iff_kerOfSurjective_rootKernelMap_le hconn).mp
      (CommHopfAlgCat.isCentral_centerDefiningIdeal H))
    ((CommHopfAlgCat.centerDefiningIdeal_le_iff H _).mpr
      ((D.isCentral_iff_kerOfSurjective_rootKernelMap_le hconn).mpr le_rfl))

/-- **The centre is contained in the torus.** -/
theorem definingIdeal_le_centerDefiningIdeal :
    T.definingIdeal ≤ CommHopfAlgCat.centerDefiningIdeal H :=
  D.definingIdeal_le_of_isCentral_of_forall_connectedSpace hconn
    (CommHopfAlgCat.isCentral_centerDefiningIdeal H)

/-- **The centre is diagonalizable with character group `X ⧸ ℤΦ`**: its coordinate ring is the group
algebra of `X ⧸ ℤΦ`. -/
noncomputable def centerCoordinateBialgEquiv :
    (H ⧸ (CommHopfAlgCat.centerDefiningIdeal H).toIdeal) ≃ₐc[R]
      MonoidAlgebra R (Multiplicative ((ULift.{u} (Fin r) →₀ ℤ) ⧸ P.rootSpan ℤ)) :=
  HopfIdeal.kerLiftBialgEquivOfEq (T.rootKernelMap P) (T.rootKernelMap_surjective P)
    (D.kerOfSurjective_rootKernelMap hconn)

/-- The identification of the coordinate ring of the centre sends the restriction of a function to
its restriction to `D(X ⧸ ℤΦ)`. -/
@[simp]
theorem centerCoordinateBialgEquiv_mk (f : H) :
    D.centerCoordinateBialgEquiv hconn (Ideal.Quotient.mk _ f) = T.rootKernelMap P f :=
  HopfIdeal.kerLiftBialgEquivOfEq_mk _ _ _ f

/-- **The centre is finite exactly when the root lattice has finite index in the character
lattice.** -/
theorem moduleFinite_centerCoordinate_iff [Nontrivial R] :
    Module.Finite R (CommHopfAlgCat.centerCoordinateHopfAlgebra H) ↔
      Finite ((ULift.{u} (Fin r) →₀ ℤ) ⧸ P.rootSpan ℤ) :=
  (DiagonalizableGroup.moduleFinite_quotient_iff_finite _ _
    (D.kerOfSurjective_rootKernelMap hconn)).trans Multiplicative.toAdd.finite_iff

/-- **The centre is trivial exactly when the roots generate the character lattice**, that is, when
the root datum is adjoint. -/
theorem centerDefiningIdeal_eq_augmentation_iff [Nontrivial R] :
    CommHopfAlgCat.centerDefiningIdeal H = HopfIdeal.augmentation R H ↔ P.rootSpan ℤ = ⊤ := by
  rw [CommHopfAlgCat.centerDefiningIdeal_eq_augmentation_iff_forall_isCentralPoint_eq_one]
  refine ⟨fun h ↦ ?_, fun h A g hg ↦ Subgroup.mem_bot.mp
    (D.center_eq_bot_of_rootSpan_eq_top hconn h A ▸ HopfAlgebra.mem_center.mpr hg)⟩
  -- The universal homomorphism `χ` from `X ⧸ ℤΦ` to units gives a central point, which is trivial.
  let X := Multiplicative ((ULift.{u} (Fin r) →₀ ℤ) ⧸ P.rootSpan ℤ)
  let χ : X →* (MonoidAlgebra R X)ˣ := (MonoidAlgebra.of R X).toHomUnits
  have hχ : D.centerPointsMulEquiv hconn _ χ = 1 := Subtype.ext <|
    h (.of R (MonoidAlgebra R X)) _ (HopfAlgebra.mem_center.mp (Subtype.property _))
  rw [map_eq_one_iff _ (MulEquiv.injective _)] at hχ
  have hof (z : X) : MonoidAlgebra.of R X z = 1 := by
    rw [← MonoidHom.coe_toHomUnits (MonoidAlgebra.of R X) z]
    exact Units.val_eq_one.mpr (DFunLike.congr_fun hχ z)
  exact Submodule.Quotient.subsingleton_iff.mp ⟨fun x y ↦ Multiplicative.ofAdd.injective <|
    MonoidAlgebra.of_injective (R := R) ((hof _).trans (hof _).symm)⟩

end Projective

end CommRing

/-! ### The centre over a field -/

section Field

variable {k : Type u} [Field k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] {T : SplitMaximalTorus k H r}
  {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y} (D : T.RootGroups P)

omit [Algebra.FiniteType k H] in
/-- A connected group over a field is geometrically connected. -/
private theorem connectedSpace_tensorProduct_of_field (E : Type u) [Field E] [IsAlgClosed E]
    [Algebra k E] : ConnectedSpace (PrimeSpectrum (E ⊗[k] H)) :=
  (geometricallyConnectedCommHopfAlgProperty_iff_connectedSpace_baseChange k E H).mp
    (.of_connectedSpace k H)

include D

/-- **The centre is a torus exactly when `X ⧸ ℤΦ` is torsion-free.** Here `G` is a connected affine
group of finite type over a field, with a system of root groups for a split maximal torus. -/
theorem torusCommHopfAlgProperty_quotient_centerDefiningIdeal_iff :
    torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient (FiniteTypeCommHopfAlgCat.of k H)
      (CommHopfAlgCat.centerDefiningIdeal H)) ↔
      IsAddTorsionFree ((ULift.{u} (Fin r) →₀ ℤ) ⧸ P.rootSpan ℤ) :=
  (DiagonalizableGroup.torus_quotient_iff_isMulTorsionFree
    (H := FiniteTypeCommHopfAlgCat.of k H) _ _
    (D.kerOfSurjective_rootKernelMap connectedSpace_tensorProduct_of_field)).trans
      isMulTorsionFree_multiplicative_iff

/-- **The centre is smooth exactly when `X ⧸ ℤΦ` has no `p`-torsion**, for a connected affine group
of finite type over a field of exponential characteristic `p`, with a system of root groups for a
split maximal torus. In characteristic zero, where `p = 1`, the condition is empty. For `SL_p` in
characteristic `p` the quotient `X ⧸ ℤΦ` is `ℤ/p`, and the centre `μ_p` is not smooth. -/
theorem smooth_quotient_centerDefiningIdeal_iff (p : ℕ) [ExpChar k p] :
    Algebra.Smooth k (H ⧸ (CommHopfAlgCat.centerDefiningIdeal H).toIdeal) ↔
      ∀ x : (ULift.{u} (Fin r) →₀ ℤ) ⧸ P.rootSpan ℤ, p • x = 0 → x = 0 := by
  let X := (ULift.{u} (Fin r) →₀ ℤ) ⧸ P.rootSpan ℤ
  let e : (H ⧸ (CommHopfAlgCat.centerDefiningIdeal H).toIdeal) ≃ₐ[k]
      MonoidAlgebra k (Multiplicative X) :=
    (D.centerCoordinateBialgEquiv connectedSpace_tensorProduct_of_field).toAlgEquiv
  have : AddGroup.FG X := Module.Finite.iff_addGroup_fg.mp inferInstance
  have he : Algebra.Smooth k (H ⧸ (CommHopfAlgCat.centerDefiningIdeal H).toIdeal) ↔
      Algebra.Smooth k (MonoidAlgebra k (Multiplicative X)) :=
    ⟨fun _ ↦ .of_equiv e, fun _ ↦ .of_equiv e.symm⟩
  have hX : (∀ g : Multiplicative X, g ^ p = 1 → g = 1) ↔ ∀ x : X, p • x = 0 → x = 0 :=
    Multiplicative.forall.trans (forall_congr' fun x ↦ by
      rw [← ofAdd_nsmul, ofAdd_eq_one, ofAdd_eq_one])
  -- The coordinate ring of `D(X)` is, by definition, the group algebra of `X`.
  exact he.trans (((smoothCommHopfAlgProperty_iff _).symm.trans
    (DiagonalizableGroup.smooth_coordinateRing_iff k p (.of (Multiplicative X)))).trans hX)

end Field

end RootGroups

end TauCeti.SplitMaximalTorus
