/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.AdjointWeight
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Vanishing
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.TorusEmbedding
public import TauCeti.Algebra.AlgebraicGroup.Torus.Basic
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.ClosedSubgroup
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector
import TauCeti.Algebra.AlgebraicGroup.BaseChange.CentralPoint
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Functoriality
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Central.Vanishing
import TauCeti.Algebra.AlgebraicGroup.Reductive.RootSpace
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Torus.CharacterLattice.Characterization
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Augmentation
import TauCeti.Algebra.Group.Equiv.Pow
import TauCeti.LinearAlgebra.RootSystem.Base.SpanInt

/-!
# The centre of a split group in terms of its root datum

Let `G = Spec H` be a connected affine group of finite type over a field `k` with a split maximal
torus `T`, and let a root model identify the character lattice and the roots of `T` with those of a
root datum with character lattice `X` and root lattice `ℤΦ`. If `T` contains the centre `Z` of `G`,
then `Z` is the diagonalizable group with character group `X ⧸ ℤΦ`. So its points over a `k`-algebra
`A` are the homomorphisms `X ⧸ ℤΦ → Aˣ`, the centre is finite exactly when `X ⧸ ℤΦ` is finite, and
it is a torus exactly when `X ⧸ ℤΦ` is torsion-free. Here `Z` is the scheme-theoretic centre, which
need not be reduced.

The hypothesis `T.definingIdeal ≤ CommHopfAlgCat.centerDefiningIdeal H` says that `T` contains the
centre. For a reductive group over a field of characteristic zero it holds by
`TauCeti.SplitMaximalTorus.definingIdeal_le_of_isCentral`.

The restriction map `centerCoordinateMap` to the intersection of the kernels of the roots is defined
over any base ring with connected spectrum. The description of the scheme-theoretic centre needs a
field. For a flat group over a domain whose generic fibre is connected, for example a reductive
group, a `k`-point of the torus is central exactly when all simple roots take the value `1` at it.

If `G` is the dual group of a reductive group, then `X` is the cocharacter lattice and `ℤΦ` the
coroot lattice of that group, so `X ⧸ ℤΦ` is its algebraic fundamental group.

## Main definitions

* `TauCeti.SplitMaximalTorus.RootModel.centerCoordinateMap`: the map `H → k[X ⧸ ℤΦ]` that restricts
  functions on `G` to the intersection of the kernels of the roots.
* `TauCeti.SplitMaximalTorus.RootModel.centerCoordinateBialgEquiv`: the coordinate ring of the
  centre is the group algebra of `X ⧸ ℤΦ`.
* `TauCeti.SplitMaximalTorus.RootModel.centerPointsMulEquiv`: the central `A`-points of `G` are the
  homomorphisms `X ⧸ ℤΦ → Aˣ`.
* `TauCeti.SplitMaximalTorus.RootModel.centerMulEquiv`: if `G(k)` is Zariski dense, the centre of
  the abstract group `G(A)` is the group of homomorphisms `X ⧸ ℤΦ → Aˣ`.

## Main results

* `TauCeti.SplitMaximalTorus.RootModel.isCentralPoint_torusPoints_iff`: a point of the torus is
  central exactly when all roots take the value `1` at it.
* `TauCeti.SplitMaximalTorus.RootModel.isCentralPoint_torusPoints_iff_forall_mem_support`: over a
  domain `k`, a `k`-point of the torus is central exactly when the simple roots take the value `1`
  at it.
* `TauCeti.SplitMaximalTorus.RootModel.isCentralPoint_cocharacterPoints_twoWeylVector`: the point
  `2ρ^∨(ε)` is central if `ε ^ 2 = 1`.
* `TauCeti.SplitMaximalTorus.RootModel.kerOfSurjective_centerCoordinateMap`: the centre is the
  intersection of the kernels of the roots.
* `TauCeti.SplitMaximalTorus.RootModel.moduleFinite_centerCoordinate_iff`: the centre is finite
  exactly when `X ⧸ ℤΦ` is.
* `TauCeti.SplitMaximalTorus.RootModel.torusCommHopfAlgProperty_quotient_centerDefiningIdeal_iff`:
  the centre is a torus exactly when `X ⧸ ℤΦ` is torsion-free.
* `TauCeti.SplitMaximalTorus.RootModel.centerDefiningIdeal_eq_augmentation_iff`: the centre is
  trivial exactly when `X = ℤΦ`.
  `TauCeti.SplitMaximalTorus.RootModel.centerDefiningIdeal_eq_augmentation_iff_of_reductive` is the
  case of a reductive group over a field of characteristic zero, where the torus contains the
  centre.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 21.
* T. A. Springer, *Reductive groups*, in *Automorphic forms, representations and L-functions*
  (1979), 2.15.
-/

public section

noncomputable section

open CategoryTheory WithConv

namespace TauCeti.SplitMaximalTorus.RootModel

universe u

section CommRing

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {k : Type u} [CommRing k]
  [ConnectedSpace (PrimeSpectrum k)] {H : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
  [Module.Projective k (Bialgebra.CotangentSpace k H)] {r : ℕ}
  {P : RootDatum ι X Y} {b : P.Base} {T : SplitMaximalTorus k H r} {B : HopfIdeal k H}
  (M : T.RootModel B b)

/-- The restriction of characters of the maximal torus to the intersection of the kernels of the
roots, as the projection of the character lattice onto its quotient by the root lattice. Over a
field, this intersection is the centre of a connected group whose centre lies in the torus: see
`kerOfSurjective_centerCoordinateMap`. -/
def centerCharacter : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →*
    Multiplicative (X ⧸ P.rootSpan ℤ) :=
  ((P.rootSpan ℤ).mkQ ∘ₗ M.characterEquiv.symm.toLinearMap).toAddMonoidHom.toMultiplicative

/-- The character of the torus with coordinates `x` restricts to its class modulo the root lattice.
-/
@[simp]
theorem centerCharacter_ofAdd (x : ULift.{u} (Fin r) →₀ ℤ) :
    M.centerCharacter (.ofAdd x) = .ofAdd (Submodule.Quotient.mk (M.characterEquiv.symm x)) :=
  (rfl)

/-- Every character of the intersection of the kernels of the roots extends to the torus. -/
theorem centerCharacter_surjective : Function.Surjective M.centerCharacter := fun y ↦ by
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ y.toAdd
  exact ⟨.ofAdd (M.characterEquiv x), by simp [hx]⟩

/-- The characters which are trivial on the intersection of the kernels of the roots are generated
by the nontrivial weights of the torus on the Lie algebra. -/
theorem ker_centerCharacter : M.centerCharacter.ker =
    Subgroup.closure (Derivation.nontrivialAdjointWeights T.coordinateMap.hom) := by
  let e := AddEquiv.toMultiplicative M.characterEquiv.toAddEquiv
  have h : M.centerCharacter.ker = (P.rootSpan ℤ).toAddSubgroup.toSubgroup.map e.toMonoidHom := by
    ext x
    rw [Subgroup.mem_map_equiv, MonoidHom.mem_ker, ← ofAdd_toAdd x, centerCharacter_ofAdd,
      ofAdd_eq_one, Submodule.Quotient.mk_eq_zero]
    simp [e]
  rw [h, RootPairing.rootSpan, Submodule.span_int_eq_addSubgroupClosure,
    AddSubgroup.toSubgroup_closure, MonoidHom.map_closure, ← M.range_root_eq]
  congr 1
  ext x
  simp [e]

/-- The restriction of functions on the group to the intersection of the kernels of the roots, the
diagonalizable subgroup of the torus with character group `X ⧸ ℤΦ`. Over a field, this subgroup is
the centre of a connected group whose centre lies in the torus: see
`kerOfSurjective_centerCoordinateMap`. -/
def centerCoordinateMap : H →ₐc[k] MonoidAlgebra k (Multiplicative (X ⧸ P.rootSpan ℤ)) :=
  (MonoidAlgebra.mapDomainBialgHom k M.centerCharacter).comp T.coordinateMap.hom

/-- The definition of `centerCoordinateMap`: restrict to the torus, then to the intersection of the
kernels of the roots. -/
theorem centerCoordinateMap_def : M.centerCoordinateMap =
    (MonoidAlgebra.mapDomainBialgHom k M.centerCharacter).comp T.coordinateMap.hom :=
  (rfl)

/-- The intersection of the kernels of the roots is a closed subgroup. -/
theorem centerCoordinateMap_surjective : Function.Surjective M.centerCoordinateMap := by
  rw [centerCoordinateMap, BialgHom.coe_comp]
  exact (MonoidAlgebra.mapDomainBialgHom_surjective_of_surjective k
    M.centerCharacter_surjective).comp T.surjective

/-- A homomorphism `χ : X ⧸ ℤΦ → Aˣ`, as an `A`-point of the intersection of the kernels of the
roots, is the point of the torus given by `χ` on the classes of characters. -/
theorem mapDomain_centerCoordinateMap {A : Type*} [CommRing A] [Algebra k A]
    (χ : Multiplicative (X ⧸ P.rootSpan ℤ) →* Aˣ) :
    BialgHom.mapDomain M.centerCoordinateMap (DiagonalizableGroup.pointsMulEquiv.symm χ) =
      M.torusPoints (χ.comp (P.rootSpan ℤ).mkQ.toAddMonoidHom.toMultiplicative) := by
  rw [centerCoordinateMap, BialgHom.mapDomain_comp, MonoidHom.comp_apply]
  have h : BialgHom.mapDomain (A := A) (MonoidAlgebra.mapDomainBialgHom k M.centerCharacter)
      (DiagonalizableGroup.pointsMulEquiv.symm χ) = M.torusPointsMulEquiv
        (χ.comp (P.rootSpan ℤ).mkQ.toAddMonoidHom.toMultiplicative) := by
    refine DiagonalizableGroup.pointsMulEquiv.injective (MonoidHom.ext fun x ↦ ?_)
    have hx := M.pointsMulEquiv_torusPointsMulEquiv
      (χ.comp (P.rootSpan ℤ).mkQ.toAddMonoidHom.toMultiplicative) x.toAdd
    rw [ofAdd_toAdd] at hx
    rw [hx, BialgHom.mapDomain_apply, ← DiagonalizableGroup.pointsMap_apply,
      DiagonalizableGroup.pointsMulEquiv_pointsMap, ← ofAdd_toAdd x]
    simp [-ofAdd_toAdd]
  rw [h]
  ext f
  rw [M.torusPoints_apply, BialgHom.mapDomain_apply_apply]

end CommRing

section IsDomain

open scoped TensorProduct

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  {k : Type u} [CommRing k] [IsDomain k] {H : _root_.CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H] [Module.Projective k (Bialgebra.CotangentSpace k H)] [Module.Flat k H]
  [ConnectedSpace (PrimeSpectrum (FractionRing k ⊗[k] H))] {r : ℕ}
  {P : RootDatum ι X Y} {b : P.Base} {T : SplitMaximalTorus k H r} {B : HopfIdeal k H}
  (M : T.RootModel B b)

/-- **A `k`-point `t` of the torus is central exactly when `t(α_i) = 1` for every simple root
`α_i`.** The group is flat with connected generic fibre over a domain; for a reductive group see
`TauCeti.reductiveCommHopfAlgPropertyOver.connectedSpace_baseChange`. For points over an algebra
over a field, and with all roots, this is
`TauCeti.SplitMaximalTorus.RootModel.isCentralPoint_torusPoints_iff`. -/
theorem isCentralPoint_torusPoints_iff_forall_mem_support (t : Multiplicative X →* kˣ) :
    HopfAlgebra.IsCentralPoint (M.torusPoints t) ↔ ∀ i ∈ b.support, t (.ofAdd (P.root i)) = 1 := by
  -- Centrality can be tested over the fraction field, where it is a condition on the roots.
  let K := FractionRing k
  let s : WithConv (MonoidAlgebra K (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) →ₐ[K] K) :=
    DiagonalizableGroup.pointsMulEquiv.symm ((Units.map (algebraMap k K : k →* K)).comp
      (DiagonalizableGroup.pointsMulEquiv (M.torusPointsMulEquiv t)))
  have hs : AlgHom.pointsBaseChange K (M.torusPoints t) =
      BialgHom.mapDomain (T.baseChange K).coordinateMap.hom s := by
    rw [torusPoints_eq_mapDomain, ← BialgHom.mapDomain_pointsBaseChange,
      SplitMaximalTorus.hom_baseChange_coordinateMap, BialgHom.monoidAlgebraBaseChange_def,
      BialgHom.mapDomain_comp, MonoidHom.comp_apply]
    refine congrArg _ (DiagonalizableGroup.baseChangePointsMulEquiv.injective ?_)
    rw [DiagonalizableGroup.baseChangePointsMulEquiv_pointsBaseChange,
      DiagonalizableGroup.baseChangePointsMulEquiv_mapDomain_scalarTensorBialgEquiv,
      MulEquiv.apply_symm_apply]
  have hroot (i : ι) : DiagonalizableGroup.charOfPoint s.ofConv
      (.ofAdd (M.characterEquiv (P.root i))) = 1 ↔ t (.ofAdd (P.root i)) = 1 := by
    simpa [s, M.charOfPoint_torusPointsMulEquiv_characterEquiv] using
      (Units.map_injective (f := (algebraMap k K : k →* K))
        (FaithfulSMul.algebraMap_injective k K)).eq_iff' (map_one _)
  rw [← HopfAlgebra.isCentralPoint_pointsBaseChange_iff (K := K), hs,
    BialgHom.isCentralPoint_mapDomain_iff, nontrivialAdjointWeights_baseChange, ← M.range_root_eq,
    Set.forall_mem_range]
  exact ⟨fun h i _ ↦ (hroot i).mp (h i), fun h i ↦ (hroot i).mpr (b.apply_ofAdd_root_eq_one h i)⟩

/-- **The point `2ρ^∨(ε)` is central if `ε ^ 2 = 1`.** For `GL_2` and `ε = -1` it is `-1`. -/
theorem isCentralPoint_cocharacterPoints_twoWeylVector {ε : kˣ} (hε : ε ^ 2 = 1) :
    haveI := M.finite_index
    HopfAlgebra.IsCentralPoint (M.cocharacterPoints (twoWeylVector P.flip b.flip) ε) := by
  have := M.finite_index
  rw [M.cocharacterPoints_apply, M.isCentralPoint_torusPoints_iff_forall_mem_support]
  intro i hi
  rw [RootPairing.cocharacterHom_apply, toAdd_ofAdd, P.toLinearMap_root_twoWeylVector_flip b hi,
    zpow_ofNat, hε]

end IsDomain

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {k : Type u} [Field k]
  {H : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {r : ℕ}
  {P : RootDatum ι X Y} {b : P.Base} {T : SplitMaximalTorus k H r} {B : HopfIdeal k H}
  (M : T.RootModel B b)

/-- **The central points of the torus.** In a connected group, a point of the split maximal torus
over a `k`-algebra is central exactly when every root takes the value `1` at it. -/
theorem isCentralPoint_torusPoints_iff [ConnectedSpace (PrimeSpectrum H)] {A : Type*} [CommRing A]
    [Algebra k A] (t : Multiplicative X →* Aˣ) :
    HopfAlgebra.IsCentralPoint (M.torusPoints t) ↔ ∀ i, t (.ofAdd (P.root i)) = 1 := by
  rw [torusPoints_eq_mapDomain, BialgHom.isCentralPoint_mapDomain_iff, ← M.range_root_eq,
    Set.forall_mem_range]
  exact forall_congr' fun i ↦ by rw [charOfPoint_torusPointsMulEquiv_characterEquiv]

/-- In a connected group, the point of the split maximal torus given by a homomorphism
`X ⧸ ℤΦ → Aˣ` is central. If the torus contains the centre, every central point has this form: see
`centerPointsMulEquiv`. -/
theorem isCentralPoint_torusPoints_comp_mkQ [ConnectedSpace (PrimeSpectrum H)] {A : Type*}
    [CommRing A] [Algebra k A] (χ : Multiplicative (X ⧸ P.rootSpan ℤ) →* Aˣ) :
    HopfAlgebra.IsCentralPoint
      (M.torusPoints (χ.comp (P.rootSpan ℤ).mkQ.toAddMonoidHom.toMultiplicative)) :=
  (M.isCentralPoint_torusPoints_iff _).mpr fun i ↦ by
    have h0 : (P.rootSpan ℤ).mkQ (P.root i) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span (Set.mem_range_self i))
    simp [h0]

variable [ConnectedSpace (PrimeSpectrum H)]
  (hZ : T.definingIdeal ≤ CommHopfAlgCat.centerDefiningIdeal H)
include M hZ

/-- **The centre is the intersection of the kernels of the roots**, if the split maximal torus
contains the centre. This is an equality of closed subgroup schemes. -/
theorem kerOfSurjective_centerCoordinateMap :
    HopfIdeal.kerOfSurjective M.centerCoordinateMap M.centerCoordinateMap_surjective =
      CommHopfAlgCat.centerDefiningIdeal H := by
  simp only [centerCoordinateMap_def]
  exact T.coordinateMap.hom.kerOfSurjective_mapDomainBialgHom_comp_eq_centerDefiningIdeal
    T.surjective (T.definingIdeal_eq_kerOfSurjective.ge.trans hZ) M.centerCharacter_surjective
    M.ker_centerCharacter _

/-- **The centre is diagonalizable with character group `X ⧸ ℤΦ`**, if the split maximal torus
contains the centre: the coordinate ring of the scheme-theoretic centre is the group algebra of
`X ⧸ ℤΦ`. -/
def centerCoordinateBialgEquiv : (H ⧸ (CommHopfAlgCat.centerDefiningIdeal H).toIdeal) ≃ₐc[k]
    MonoidAlgebra k (Multiplicative (X ⧸ P.rootSpan ℤ)) :=
  HopfIdeal.kerLiftBialgEquivOfEq M.centerCoordinateMap
    M.centerCoordinateMap_surjective (M.kerOfSurjective_centerCoordinateMap hZ)

/-- The identification of the coordinate ring of the centre sends the restriction of a function to
its image under `centerCoordinateMap`. -/
@[simp]
theorem centerCoordinateBialgEquiv_mk (f : H) :
    M.centerCoordinateBialgEquiv hZ (Ideal.Quotient.mk _ f) = M.centerCoordinateMap f :=
  HopfIdeal.kerLiftBialgEquivOfEq_mk _ _ _ f

/-- **The centre is finite exactly when the root lattice has finite index in the character
lattice**, if the split maximal torus contains the centre. -/
theorem moduleFinite_centerCoordinate_iff :
    Module.Finite k (CommHopfAlgCat.centerCoordinateHopfAlgebra H) ↔
      Finite (X ⧸ P.rootSpan ℤ) :=
  (DiagonalizableGroup.moduleFinite_quotient_iff_finite _ _
    (M.kerOfSurjective_centerCoordinateMap hZ)).trans Multiplicative.toAdd.finite_iff

/-- **The centre is a torus exactly when `X ⧸ ℤΦ` is torsion-free**, if the split maximal torus
contains the centre. -/
theorem torusCommHopfAlgProperty_quotient_centerDefiningIdeal_iff :
    torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient (FiniteTypeCommHopfAlgCat.of k H)
      (CommHopfAlgCat.centerDefiningIdeal H)) ↔ IsAddTorsionFree (X ⧸ P.rootSpan ℤ) :=
  (DiagonalizableGroup.torus_quotient_iff_isMulTorsionFree (H := FiniteTypeCommHopfAlgCat.of k H)
    _ _ (M.kerOfSurjective_centerCoordinateMap hZ)).trans
      isMulTorsionFree_multiplicative_iff

/-- **The points of the centre.** If the split maximal torus contains the centre, the central
`A`-points of the group are the homomorphisms `X ⧸ ℤΦ → Aˣ`. The point attached to `χ` is computed
in the torus by `coe_centerPointsMulEquiv_apply`, and the isomorphism is natural in `A` by
`mapValue_centerPointsMulEquiv`. -/
def centerPointsMulEquiv (A : Type*) [CommRing A] [Algebra k A] :
    (Multiplicative (X ⧸ P.rootSpan ℤ) →* Aˣ) ≃* HopfAlgebra.center k H A :=
  have h : (BialgHom.mapDomain (A := A) M.centerCoordinateMap).range =
      HopfAlgebra.center k H A := by
    rw [centerCoordinateMap_def]
    exact T.coordinateMap.hom.range_mapDomain_mapDomainBialgHom_comp_eq_center T.surjective
      (T.definingIdeal_eq_kerOfSurjective.ge.trans hZ) M.centerCharacter_surjective
      M.ker_centerCharacter A
  (DiagonalizableGroup.pointsMulEquiv (R := k)).symm.trans <|
    (MonoidHom.ofInjective
      (BialgHom.mapDomain_injective_of_surjective _ M.centerCoordinateMap_surjective)).trans <|
      MulEquiv.subgroupCongr h

/-- The central point attached to `χ : X ⧸ ℤΦ → Aˣ` is the point of the torus given by `χ` on the
classes of characters. -/
@[simp]
theorem coe_centerPointsMulEquiv_apply {A : Type*} [CommRing A] [Algebra k A]
    (χ : Multiplicative (X ⧸ P.rootSpan ℤ) →* Aˣ) :
    (M.centerPointsMulEquiv hZ A χ : WithConv (H →ₐ[k] A)) =
      M.torusPoints (χ.comp (P.rootSpan ℤ).mkQ.toAddMonoidHom.toMultiplicative) := by
  rw [← M.mapDomain_centerCoordinateMap, centerPointsMulEquiv, MulEquiv.trans_apply,
    MulEquiv.trans_apply, MulEquiv.subgroupCongr_apply, MonoidHom.ofInjective_apply]

/-- A central point is the point of the torus given by the homomorphism `X ⧸ ℤΦ → Aˣ` attached to
it. -/
@[simp]
theorem torusPoints_centerPointsMulEquiv_symm {A : Type*} [CommRing A] [Algebra k A]
    (g : HopfAlgebra.center k H A) :
    M.torusPoints (((M.centerPointsMulEquiv hZ A).symm g).comp
      (P.rootSpan ℤ).mkQ.toAddMonoidHom.toMultiplicative) = g := by
  rw [← M.coe_centerPointsMulEquiv_apply hZ, MulEquiv.apply_symm_apply]

/-- The parametrization of the central points is natural in the `k`-algebra. -/
theorem mapValue_centerPointsMulEquiv {A A' : Type*} [CommRing A] [Algebra k A] [CommRing A']
    [Algebra k A'] (f : A →ₐ[k] A') (χ : Multiplicative (X ⧸ P.rootSpan ℤ) →* Aˣ) :
    f.mapValue (M.centerPointsMulEquiv hZ A χ : WithConv (H →ₐ[k] A)) =
      M.centerPointsMulEquiv hZ A' ((Units.map f.toMonoidHom).comp χ) := by
  rw [coe_centerPointsMulEquiv_apply, coe_centerPointsMulEquiv_apply, M.mapValue_torusPoints,
    MonoidHom.comp_assoc]

/-- **The centre is trivial exactly when the roots span the character lattice**, if the split
maximal torus contains the centre. If the centre is trivial, the torus does contain it: see
`rootSpan_eq_top_of_centerDefiningIdeal_eq_augmentation`. -/
theorem centerDefiningIdeal_eq_augmentation_iff :
    CommHopfAlgCat.centerDefiningIdeal H = HopfIdeal.augmentation k H ↔ P.rootSpan ℤ = ⊤ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · refine (Submodule.eq_top_iff').mpr fun x ↦ ?_
    obtain ⟨f, hf⟩ := M.centerCoordinateMap_surjective
      (MonoidAlgebra.of k _ (.ofAdd ((P.rootSpan ℤ).mkQ x)))
    -- The function `f` restricts to a constant function on the trivial group.
    have hmem : f - algebraMap k H (Coalgebra.counit f) ∈
        HopfIdeal.kerOfSurjective M.centerCoordinateMap M.centerCoordinateMap_surjective := by
      rw [M.kerOfSurjective_centerCoordinateMap hZ, h]
      simp
    rw [HopfIdeal.mem_kerOfSurjective, map_sub, sub_eq_zero, hf, AlgHomClass.commutes] at hmem
    have hx : x ∈ P.rootSpan ℤ ∧ 1 = Coalgebra.counit (R := k) f := by
      simpa [MonoidAlgebra.single_inj] using hmem
    exact hx.1
  · refine (CommHopfAlgCat.centerDefiningIdeal_eq_augmentation_iff_forall_isCentralPoint_eq_one
      H).mpr fun A g hg ↦ ?_
    have : Subsingleton (X ⧸ P.rootSpan ℤ) := Submodule.Quotient.subsingleton_iff.mpr h
    have h1 : (M.centerPointsMulEquiv hZ A).symm ⟨g, HopfAlgebra.mem_center.mpr hg⟩ = 1 :=
      MonoidHom.ext fun x ↦ by rw [Subsingleton.elim x 1, map_one, map_one]
    exact congrArg Subtype.val ((MulEquiv.symm_apply_eq _).mp h1 |>.trans (map_one _))

omit hZ in
/-- **If the centre is trivial, the roots span the character lattice.** -/
theorem rootSpan_eq_top_of_centerDefiningIdeal_eq_augmentation
    (h : CommHopfAlgCat.centerDefiningIdeal H = HopfIdeal.augmentation k H) :
    P.rootSpan ℤ = ⊤ :=
  (M.centerDefiningIdeal_eq_augmentation_iff (h ▸ HopfIdeal.le_augmentation k H _)).mp h

omit [ConnectedSpace (PrimeSpectrum H)] hZ in
/-- **A split reductive group has trivial centre exactly when the roots span the characters of the
torus**, over a field of characteristic zero. -/
theorem centerDefiningIdeal_eq_augmentation_iff_of_reductive [CharZero k]
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) :
    CommHopfAlgCat.centerDefiningIdeal H = HopfIdeal.augmentation k H ↔ P.rootSpan ℤ = ⊤ :=
  have : ConnectedSpace (PrimeSpectrum H) := hH.geometricallyConnected.connectedSpace
  M.centerDefiningIdeal_eq_augmentation_iff
    (definingIdeal_le_of_isCentral hH T (CommHopfAlgCat.isCentral_centerDefiningIdeal H))

/-- **The centre of the abstract group of points.** If the split maximal torus contains the centre
and the rational points are Zariski dense, then for every `k`-algebra `A` the centre of the abstract
group `G(A)` is the group of homomorphisms `X ⧸ ℤΦ → Aˣ`. The density holds for reduced groups over
an algebraically closed field, by `TauCeti.HopfIdeal.vanishingIdeal_top`. -/
def centerMulEquiv (hk : HopfIdeal.vanishingIdeal (⊤ : Subgroup (WithConv (H →ₐ[k] k))) = ⊥)
    (A : Type*) [CommRing A] [Algebra k A] :
    (Multiplicative (X ⧸ P.rootSpan ℤ) →* Aˣ) ≃* Subgroup.center (WithConv (H →ₐ[k] A)) :=
  (M.centerPointsMulEquiv hZ A).trans <| MulEquiv.subgroupCongr <| Subgroup.ext fun _ ↦
    HopfAlgebra.mem_center.trans
      (HopfAlgebra.isCentralPoint_iff_mem_center_of_vanishingIdeal_top_eq_bot hk)

/-- The element of the centre of `G(A)` attached to `χ : X ⧸ ℤΦ → Aˣ` is the point of the torus
given by `χ` on the classes of characters. -/
@[simp]
theorem coe_centerMulEquiv_apply
    (hk : HopfIdeal.vanishingIdeal (⊤ : Subgroup (WithConv (H →ₐ[k] k))) = ⊥)
    {A : Type*} [CommRing A] [Algebra k A] (χ : Multiplicative (X ⧸ P.rootSpan ℤ) →* Aˣ) :
    (M.centerMulEquiv hZ hk A χ : WithConv (H →ₐ[k] A)) =
      M.torusPoints (χ.comp (P.rootSpan ℤ).mkQ.toAddMonoidHom.toMultiplicative) := by
  rw [centerMulEquiv, MulEquiv.trans_apply, MulEquiv.subgroupCongr_apply,
    coe_centerPointsMulEquiv_apply]

/-- An element of the centre of `G(A)` is the point of the torus given by the homomorphism
`X ⧸ ℤΦ → Aˣ` attached to it. -/
@[simp]
theorem torusPoints_centerMulEquiv_symm
    (hk : HopfIdeal.vanishingIdeal (⊤ : Subgroup (WithConv (H →ₐ[k] k))) = ⊥)
    {A : Type*} [CommRing A] [Algebra k A] (g : Subgroup.center (WithConv (H →ₐ[k] A))) :
    M.torusPoints (((M.centerMulEquiv hZ hk A).symm g).comp
      (P.rootSpan ℤ).mkQ.toAddMonoidHom.toMultiplicative) = g := by
  rw [← M.coe_centerMulEquiv_apply hZ hk, MulEquiv.apply_symm_apply]

end TauCeti.SplitMaximalTorus.RootModel
