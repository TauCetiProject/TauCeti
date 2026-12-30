/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.IdentityComponent
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Parabolic.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.Stabilizer
public import TauCeti.Algebra.AlgebraicGroup.Representation.VectorStabilizer
import TauCeti.Algebra.AlgebraicGroup.Borel.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Borel.Subgroup
import TauCeti.Algebra.AlgebraicGroup.Connected.Descent
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.BaseChange
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Smooth
import TauCeti.Algebra.AlgebraicGroup.Parabolic.LinearlyReductive
import TauCeti.Algebra.AlgebraicGroup.Representation.Coinvariants
import TauCeti.Algebra.AlgebraicGroup.Representation.Fixed
import TauCeti.Algebra.AlgebraicGroup.Representation.Stabilizer.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Solvable.Tangent
import TauCeti.Algebra.Coalgebra.Comodule.LinearHom.Basic
import TauCeti.Algebra.Coalgebra.Subcomodule.Finite
import TauCeti.Algebra.Lie.Solvable.Derived

/-!
# Equivariance for a parabolic subgroup

Let `P` be a parabolic subgroup of a smooth geometrically connected affine group `G` over a field
`k`. Since `G/P` is proper and connected, every function on `G` that is invariant under right
translation by `P` is constant. Hence a vector of a representation of `G` that is fixed by `P` is
fixed by `G`, and a linear map between representations of `G` that commutes with `P` commutes with
`G`.

In characteristic zero this can be read on Lie algebras: a linear map that commutes with `Lie P`
commutes with `Lie G`. This has a form for a subspace `W` of a representation `M` of an arbitrary
affine group `G` of finite type, when `W` is stable under `Lie P` but not necessarily under `G`. A
linear map from `W` to a representation of `G` that commutes with `Lie P` commutes with every
element of `Lie G` that preserves `W`. For the proof, the statement above is applied to the identity
component of the stabilizer of `W`, in which the identity component of `P` is again parabolic.

In Hopf coordinates the order is reversed: `J ≤ I` says that the subgroup cut out by `J` contains
the subgroup cut out by `I`, and `I = ⊥` says that it is the whole group.

## Main declarations

* `TauCeti.HopfIdeal.IsParabolic.map_of_le`: a parabolic subgroup of `G` is a parabolic subgroup of
  every closed subgroup of `G` containing it.
* `TauCeti.HopfIdeal.IsParabolic.identityComponent`: the identity component of a parabolic subgroup
  is parabolic.
* `TauCeti.HopfIdeal.IsParabolic.coinvariants_eq_bot`: the functions on `G` invariant under a
  parabolic subgroup are the constants.
* `TauCeti.HopfIdeal.IsParabolic.stabilizerHopfIdeal_eq_bot`: a vector fixed by a parabolic subgroup
  is fixed by `G`.
* `TauCeti.HopfIdeal.IsParabolic.map_coact`: a linear map that commutes with a parabolic subgroup
  commutes with `G`.
* `TauCeti.HopfIdeal.IsParabolic.map_differential`: the infinitesimal version, in characteristic
  zero.
* `TauCeti.HopfIdeal.IsParabolic.map_differential_of_mapsTo`: the infinitesimal version for a linear
  map on a subspace stable under the Lie algebra of a parabolic subgroup.
* `TauCeti.HopfIdeal.IsBorelCandidate.exists_ne_zero_forall_differential_lie_eq_zero`: Lie's theorem
  for the Lie algebra of a smooth connected solvable subgroup acting on a subspace of a
  representation.
* `TauCeti.HopfIdeal.IsParabolic.differential_comm_of_mapsTo`: if `Lie P` acts on a subspace by
  commuting operators, then so do the elements of `Lie G` that preserve the subspace.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §11.
* J. E. Humphreys, *Linear Algebraic Groups*, GTM 21 (1975), §21.
* J. S. Milne, *Algebraic Groups* (2017), Chapter 17.
-/

public section

open CategoryTheory WithConv
open scoped TensorProduct

namespace TauCeti.HopfIdeal

universe u v w

section MapOfLe

variable {k : Type u} [Field k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
  {I J : HopfIdeal k H}

/-- A parabolic subgroup of an affine group of finite type is a parabolic subgroup of every closed
subgroup containing it. In the order on Hopf ideals, `J ≤ I` says that the subgroup cut out by `J`
contains the parabolic subgroup cut out by `I`. -/
theorem IsParabolic.map_of_le (hI : IsParabolic k H I) (hJI : J ≤ I) :
    IsParabolic k (CommHopfAlgCat.quotient H J)
      (I.map (Bialgebra.Quotient.mkBialgHom J.toIdeal)) := by
  let K := AlgebraicClosure k
  obtain ⟨B, hB, hIB⟩ := hI.exists_le_isBorelOverAlgClosed
  let q := CommHopfAlgCat.mkQuotient H J
  let qK := CommHopfAlgCat.baseChangeMap (K := K) q
  have hq : Function.Surjective q.hom := CommHopfAlgCat.mkQuotient_surjective H J
  have hqK : Function.Surjective qK.hom := CommHopfAlgCat.baseChangeMap_surjective q hq
  have hJB : CommHopfAlgCat.baseChangeHopfIdeal (K := K) J ≤ B :=
    (CommHopfAlgCat.baseChangeHopfIdeal_mono hJI).trans hIB
  refine (isParabolic_iff k _ _).mpr ⟨?_, B.map qK.hom, ?_, ?_⟩
  · have h := hI.smooth
    rw [← comapOfSurjective_map_mkBialgHom hJI, smoothCommHopfAlgProperty_iff] at h
    exact (smoothCommHopfAlgProperty_iff _).mpr
      ((q.smooth_quotient_comapOfSurjective_iff hq _).mp h)
  · refine IsBorelOverAlgClosed.of_comapOfSurjective
      (H := FiniteTypeCommHopfAlgCat.baseChange (K := K)
        ⟨H, (finiteTypeCommHopfAlgProperty_iff H).2 inferInstance⟩)
      (K := FiniteTypeCommHopfAlgCat.baseChange (K := K)
        ⟨CommHopfAlgCat.quotient H J, (finiteTypeCommHopfAlgProperty_iff _).2 inferInstance⟩)
      (ObjectProperty.homMk qK) hqK ?_
    convert hB using 1
    refine (comapOfSurjective_map B qK.hom hqK).trans (sup_eq_left.mpr ?_)
    refine le_trans (fun x hx ↦ ?_) hJB
    rw [CommHopfAlgCat.mem_baseChangeHopfIdeal_iff]
    exact (mem_kerOfSurjective ..).mp hx
  · exact (CommHopfAlgCat.baseChangeHopfIdeal_map q I).trans_le (map_mono _ hIB)

/-- The identity component of a parabolic subgroup of an affine group of finite type is a parabolic
subgroup. -/
theorem IsParabolic.identityComponent {k : Type u} [Field k]
    {H : FiniteTypeCommHopfAlgCat.{u, u} k} {I : HopfIdeal k H} (hI : IsParabolic k H.obj I) :
    IsParabolic k H.obj I.identityComponent := by
  let K := AlgebraicClosure k
  obtain ⟨J, hJ, hIJ⟩ := hI.exists_le_isBorelOverAlgClosed
  have : Algebra.Smooth k (CommHopfAlgCat.quotient H.obj I) :=
    (smoothCommHopfAlgProperty_iff _).mp hI.smooth
  refine (isParabolic_iff k _ _).mpr
    ⟨(smoothCommHopfAlgProperty_iff _).mpr I.smooth_identityComponent, J, hJ, ?_⟩
  have := ((isBorelOverAlgClosed_iff ..).mp hJ).2.prop.geometricallyConnected.connectedSpace
  have : ConnectedSpace (PrimeSpectrum (CommHopfAlgCat.quotient _ J)) := this
  -- Let `P` be cut out by `I`. The inclusion `φ` of the Borel subgroup in the geometric fibre
  -- of `P` factors through the identity component, whose formation commutes with base change.
  let φ := (CommHopfAlgCat.quotientBaseChangeIso (K := K) I).inv ≫
    CommHopfAlgCat.quotientMapOfLe _ hIJ
  have hφ : CommHopfAlgCat.baseChangeMap (K := K) (CommHopfAlgCat.mkQuotient H.obj I) ≫ φ =
      CommHopfAlgCat.mkQuotient _ J := by
    rw [← CommHopfAlgCat.mkQuotient_comp_quotientBaseChangeIso_hom, Category.assoc,
      Iso.hom_inv_id_assoc, CommHopfAlgCat.mkQuotient_comp_quotientMapOfLe]
  rw [← toIdeal_le_toIdeal, CommHopfAlgCat.baseChangeHopfIdeal_toIdeal, Ideal.map_le_iff_le_comap]
  intro x hx
  have h1 := CommHopfAlgCat.one_tmul_mem_baseChangeHopfIdeal (K := K)
    ((mem_identityComponent I x).mp hx)
  rw [CommHopfAlgCat.baseChangeHopfIdeal_identityComponentHopfIdeal] at h1
  have h2 := HopfAlgebra.identityComponentHopfIdeal_toIdeal_le_ker φ.hom (mem_toIdeal.mpr h1)
  have h3 := congrArg (·.hom ((1 : K) ⊗ₜ[k] x)) hφ
  rw [CommHopfAlgCat.hom_comp, BialgHom.comp_apply, CommHopfAlgCat.baseChangeMap_apply_tmul] at h3
  exact mem_toIdeal.mpr ((CommHopfAlgCat.mkQuotient_eq_zero_iff _ J _).mp (h3.symm.trans h2))

end MapOfLe

section Smooth

variable {k : Type u} [Field k] {H : CommHopfAlgCat.{u} k} [Algebra.Smooth k H]
  {I : HopfIdeal k H} {M : Type v} [AddCommGroup M] [Module k M] [Comodule k H M]
  {N : Type w} [AddCommGroup N] [Module k N] [Comodule k H N]

/-- **Functions invariant under a parabolic subgroup are constant.** Let `P` be a parabolic subgroup
of a smooth geometrically connected affine group `G` over a field, cut out by `I`. Then a function
on `G` that is invariant under right translation by `P` is constant. -/
theorem IsParabolic.coinvariants_eq_bot (hI : IsParabolic k H I)
    (hH : geometricallyConnectedCommHopfAlgProperty k H) : I.coinvariants = ⊥ := by
  let K := AlgebraicClosure k
  let G : FiniteTypeCommHopfAlgCat.{u, u} K := FiniteTypeCommHopfAlgCat.baseChange (K := K)
    ⟨H, (finiteTypeCommHopfAlgProperty_iff H).2 inferInstance⟩
  have : Algebra.Smooth K G := Algebra.Smooth.baseChange k H K
  have : IsReduced G := isReduced_of_smooth K G
  have : ConnectedSpace (PrimeSpectrum G) := hH.connectedSpace_algebraicClosureBaseChange
  obtain ⟨J, hJ, hIJ⟩ := hI.exists_le_isBorelOverAlgClosed
  have hbot := hJ.coinvariants_eq_bot_of_le (G := G) hIJ
  refine eq_bot_iff.mpr fun x hx ↦ Algebra.mem_bot.mpr ⟨Coalgebra.counit (R := k) x, ?_⟩
  have hx' : (1 : K) ⊗ₜ[k] x ∈
      (CommHopfAlgCat.baseChangeHopfIdeal (K := K) I).coinvariants :=
    CommHopfAlgCat.tmul_mem_coinvariants_baseChangeHopfIdeal I 1 hx
  rw [hbot] at hx'
  obtain ⟨c, hc⟩ := Algebra.mem_bot.mp hx'
  have hε := congrArg (Coalgebra.counit (R := K)) hc
  rw [Bialgebra.counit_algebraMap] at hε
  refine Algebra.TensorProduct.includeRight_injective (R := k) (A := K)
    (algebraMap k K).injective ?_
  rw [Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.includeRight_apply, ← hc, hε,
    Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.counit_tmul,
    CommSemiring.counit_apply, TensorProduct.tmul_smul, Algebra.TensorProduct.one_def, smul_assoc,
    one_smul]

/-- **A vector fixed by a parabolic subgroup is fixed by the whole group.** Here `G` is a smooth
geometrically connected affine group over a field, `I` cuts out the parabolic subgroup, and `m` is a
vector of a representation of `G` of any dimension. -/
theorem IsParabolic.stabilizerHopfIdeal_eq_bot (hI : IsParabolic k H I)
    (hH : geometricallyConnectedCommHopfAlgProperty k H) {m : M}
    (hm : Comodule.stabilizerHopfIdeal k H m ≤ I) :
    Comodule.stabilizerHopfIdeal k H m = ⊥ := by
  refine eq_bot_iff.mpr ((Comodule.stabilizerHopfIdeal_le_iff m ⊥).mpr fun φ ↦ ?_)
  have hc : Comodule.matrixCoefficient (R := k) (C := H) φ m ∈ I.coinvariants := by
    refine I.matrixCoefficient_mem_coinvariants_of_quotient_coact_eq_tmul_one M φ m ?_
    rw [I.quotient_coact_eq_tmul_one_iff]
    intro ψ
    exact sub_eq_zero.mp ((Ideal.Quotient.mk I.toIdeal).map_sub _ _ ▸
      Ideal.Quotient.eq_zero_iff_mem.mpr ((Comodule.stabilizerHopfIdeal_le_iff m I).mp hm ψ))
  rw [hI.coinvariants_eq_bot hH] at hc
  obtain ⟨c, hc⟩ := Algebra.mem_bot.mp hc
  have := congrArg (Coalgebra.counit (R := k)) hc
  rw [Bialgebra.counit_algebraMap, Comodule.counit_matrixCoefficient] at this
  rw [← hc, this, sub_self]
  exact zero_mem _

attribute [local instance] Comodule.linearHom

/-- **Equivariance for a parabolic subgroup implies equivariance**, for finite-dimensional sources.
The general case is `IsParabolic.map_coact`. -/
private theorem IsParabolic.map_coact_of_finite [Module.Finite k M] (hI : IsParabolic k H I)
    (hH : geometricallyConnectedCommHopfAlgProperty k H) {f : M →ₗ[k] N}
    (hf : letI q := Bialgebra.Quotient.mkBialgHom (R := k) I.toIdeal
      letI : Comodule k (H ⧸ I.toIdeal) M := Comodule.Corestrict q.toCoalgHom
      letI : Comodule k (H ⧸ I.toIdeal) N := Comodule.Corestrict q.toCoalgHom
      TensorProduct.map f LinearMap.id ∘ₗ Comodule.coact (R := k) (C := H ⧸ I.toIdeal) =
        Comodule.coact (R := k) (C := H ⧸ I.toIdeal) ∘ₗ f) :
    TensorProduct.map f LinearMap.id ∘ₗ Comodule.coact (R := k) (C := H) =
        Comodule.coact (R := k) (C := H) ∘ₗ f := by
  -- The map `f` is a vector of the representation `Hom(M, N)` that `P` fixes.
  rw [← Comodule.mem_fixedSubcomodule_linearHom_iff, Comodule.mem_fixedSubcomodule,
    ← Comodule.stabilizerHopfIdeal_eq_bot_iff]
  refine hI.stabilizerHopfIdeal_eq_bot hH ?_
  rw [← toIdeal_le_toIdeal]
  refine ((Comodule.stabilizerHopfIdeal_le_ker_iff f
    (toConv (Ideal.Quotient.mkₐ k I.toIdeal))).mpr ?_).trans (Ideal.Quotient.mkₐ_ker k I.toIdeal).le
  rw [Comodule.endOfPoint_linearHom_one_tmul_eq_iff]
  let q := Bialgebra.Quotient.mkBialgHom (R := k) I.toIdeal
  let : Comodule k (H ⧸ I.toIdeal) M := Comodule.Corestrict q.toCoalgHom
  let : Comodule k (H ⧸ I.toIdeal) N := Comodule.Corestrict q.toCoalgHom
  have := Comodule.baseChange_comp_endOfPoint (⟨f, hf⟩ : Comodule.Hom k (H ⧸ I.toIdeal) M N)
    (AlgHom.id k _)
  rwa [Comodule.endOfPoint_corestrict, Comodule.endOfPoint_corestrict] at this

/-- **A linear map that commutes with a parabolic subgroup commutes with the whole group.** Let `P`
be a parabolic subgroup, cut out by `I`, of a smooth geometrically connected affine group `G` over a
field, and let `M` and `N` be representations of `G` of any dimension. If a linear map `f : M → N`
is a morphism of the representations restricted to `P`, then it is a morphism of representations of
`G`. -/
theorem IsParabolic.map_coact (hI : IsParabolic k H I)
    (hH : geometricallyConnectedCommHopfAlgProperty k H) {f : M →ₗ[k] N}
    (hf : letI q := Bialgebra.Quotient.mkBialgHom (R := k) I.toIdeal
      letI : Comodule k (H ⧸ I.toIdeal) M := Comodule.Corestrict q.toCoalgHom
      letI : Comodule k (H ⧸ I.toIdeal) N := Comodule.Corestrict q.toCoalgHom
      TensorProduct.map f LinearMap.id ∘ₗ Comodule.coact (R := k) (C := H ⧸ I.toIdeal) =
        Comodule.coact (R := k) (C := H ⧸ I.toIdeal) ∘ₗ f) :
    TensorProduct.map f LinearMap.id ∘ₗ Comodule.coact (R := k) (C := H) =
        Comodule.coact (R := k) (C := H) ∘ₗ f := by
  ext m
  obtain ⟨W, hW, hm⟩ := Subcomodule.exists_finite_subcomodule_mem (R := k) (C := H) m
  let q := Bialgebra.Quotient.mkBialgHom (R := k) I.toIdeal
  let : Comodule k (H ⧸ I.toIdeal) M := Comodule.Corestrict q.toCoalgHom
  let : Comodule k (H ⧸ I.toIdeal) N := Comodule.Corestrict q.toCoalgHom
  let : Comodule k (H ⧸ I.toIdeal) W := Comodule.Corestrict q.toCoalgHom
  let g : Comodule.Hom k (H ⧸ I.toIdeal) W N :=
    Comodule.Hom.comp ⟨f, hf⟩ (Comodule.corestrictHom q.toCoalgHom (Subcomodule.subtype W))
  have : Module.Finite k W := hW
  have h := LinearMap.congr_fun (hI.map_coact_of_finite hH g.map_coact) ⟨m, hm⟩
  have hm' := LinearMap.congr_fun W.subtype.map_coact ⟨m, hm⟩
  -- Restricting a comodule morphism along `q` does not change the underlying linear map.
  have hg : g.toLinearMap = f ∘ₗ W.subtype.toLinearMap := LinearMap.ext fun _ ↦ rfl
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at h hm' ⊢
  rw [hg, ← LinearMap.comp_id (LinearMap.id (R := k) (M := H)), TensorProduct.map_comp,
    LinearMap.comp_apply, hm', LinearMap.comp_apply] at h
  have hs : W.subtype.toLinearMap ⟨m, hm⟩ = m := Subcomodule.subtype_apply ..
  rwa [hs] at h

end Smooth

section CharZero

variable {k : Type u} [Field k] [CharZero k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}
  {I : HopfIdeal k H} {M : Type v} [AddCommGroup M] [Module k M] [Comodule k H M]
  {N : Type w} [AddCommGroup N] [Module k N] [Comodule k H N]

/-- **A linear map that commutes with the Lie algebra of a parabolic subgroup commutes with the Lie
algebra of the whole group**, for a geometrically connected group. The general case is
`IsParabolic.map_differential`. -/
private theorem IsParabolic.map_differential_of_geometricallyConnected (hI : IsParabolic k H.obj I)
    (hH : geometricallyConnectedCommHopfAlgProperty k H.obj) {f : M →ₗ[k] N}
    (hf : ∀ d ∈ I.lieSubalgebra (B := k), ∀ m, f (Comodule.differential (R := k) (H := H) d m) =
      Comodule.differential (R := k) (H := H) d (f m))
    (d : Derivation k H (Bialgebra.CounitAlgebra k H k)) (m : M) :
    f (Comodule.differential (R := k) (H := H) d m) =
      Comodule.differential (R := k) (H := H) d (f m) := by
  have : Algebra.Smooth k H.obj :=
    (smoothCommHopfAlgProperty_iff _).mp (smoothCommHopfAlgProperty_of_charZero k _)
  -- The identity component `P` of the parabolic subgroup is parabolic and has the same Lie algebra.
  let P := I.identityComponent
  refine (f.map_coact_iff_map_differential_of_geometricallyConnected hH).mp
    (hI.identityComponent.map_coact hH ?_) d m
  let q := Bialgebra.Quotient.mkBialgHom (R := k) P.toIdeal
  let : Comodule k (H ⧸ P.toIdeal) M := Comodule.Corestrict q.toCoalgHom
  let : Comodule k (H ⧸ P.toIdeal) N := Comodule.Corestrict q.toCoalgHom
  refine (f.map_coact_iff_map_differential_of_geometricallyConnected
    (H := CommHopfAlgCat.quotient H.obj P) I.geometricallyConnected_identityComponent).mpr
      fun e m ↦ ?_
  have he : (P.quotientLieEquiv (B := k) e : Derivation k H (Bialgebra.CounitAlgebra k H k)) ∈
      I.lieSubalgebra (B := k) := by
    rw [← lieSubalgebra_identityComponent]
    exact (P.quotientLieEquiv (B := k) e).property
  have h := hf _ he m
  rw [quotientLieEquiv_apply_coe, quotientLieHom_apply] at h
  exact (congrArg f (Comodule.differential_corestrict M q e m)).trans
    (h.trans (Comodule.differential_corestrict N q e (f m)).symm)

/-- **A linear map on a subspace that commutes with the Lie algebra of a parabolic subgroup.** Let
`G` be an affine group of finite type over a field of characteristic zero, let `I` cut out a
parabolic subgroup `P`, and let `W` be a subspace of a representation `M` of `G` that is stable
under `Lie P`. Let `f` be a linear map from `W` to a representation `N` of `G` that commutes with
the elements of `Lie P`. Then `f` commutes with every `d ∈ Lie G` that maps `W` to itself. -/
theorem IsParabolic.map_differential_of_mapsTo (hI : IsParabolic k H.obj I) {W : Submodule k M}
    (hW : ∀ y ∈ I.lieSubalgebra (B := k), ∀ v ∈ W,
      Comodule.differential (R := k) (H := H) y v ∈ W) {f : W →ₗ[k] N}
    (hf : ∀ (y) (hy : y ∈ I.lieSubalgebra (B := k)) (x : W),
      f ⟨_, hW y hy x x.property⟩ = Comodule.differential (R := k) (H := H) y (f x))
    {d : Derivation k H (Bialgebra.CounitAlgebra k H k)}
    (hd : ∀ x ∈ W, Comodule.differential (R := k) (H := H) d x ∈ W) (x : W) :
    f ⟨_, hd x x.property⟩ = Comodule.differential (R := k) (H := H) d (f x) := by
  -- The identity component of `P` is a parabolic subgroup of the identity component `S` of the
  -- stabilizer of `W`.
  let S := (W.stabilizerHopfIdeal H).identityComponent
  have hc := I.geometricallyConnected_identityComponent
  have hSI : S ≤ I.identityComponent := by
    refine identityComponent_le_of_le (le_of_lieSubalgebra_le_of_geometricallyConnected hc
      fun z hz ↦ (W.mem_lieSubalgebra_stabilizerHopfIdeal_iff z).mpr (hW z ?_)) hc
    rwa [lieSubalgebra_identityComponent] at hz
  -- `W` is a representation of `S`.
  let q := Bialgebra.Quotient.mkBialgHom (R := k) S.toIdeal
  let : Comodule k (H ⧸ S.toIdeal) M := Comodule.Corestrict q.toCoalgHom
  let : Comodule k (H ⧸ S.toIdeal) N := Comodule.Corestrict q.toCoalgHom
  let W' : Subcomodule k (H ⧸ S.toIdeal) M := .ofSubmodule W <|
    (Submodule.stabilizerHopfIdeal_eq_bot_iff W).mp <|
      (W.stabilizerHopfIdeal_corestrict_eq_bot_iff q).mpr fun y hy ↦
        Ideal.Quotient.eq_zero_iff_mem.mpr (le_identityComponent _ hy)
  let i : W' →ₗ[k] W := (SMulMemClass.subtype W').codRestrict W fun x ↦ x.property
  have hval (e : Derivation k (H ⧸ S.toIdeal) (Bialgebra.CounitAlgebra k (H ⧸ S.toIdeal) k))
      (y : W') : ((Comodule.differential (R := k) (H := H ⧸ S.toIdeal) e y : W') : M) =
        Comodule.differential (R := k) (H := H) (derivationComp q e) (y : M) := by
    have h := (Subcomodule.subtype W').map_differential e y
    rw [Subcomodule.subtype_apply, Subcomodule.subtype_apply] at h
    exact h.trans (Comodule.differential_corestrict M q e _)
  -- `d` lies in the Lie algebra of `S`.
  have hdS : d ∈ S.lieSubalgebra (B := k) := by
    rw [lieSubalgebra_identityComponent]
    exact (W.mem_lieSubalgebra_stabilizerHopfIdeal_iff d).mpr hd
  let d' := (S.quotientLieEquiv (B := k)).symm ⟨d, hdS⟩
  have hd' : derivationComp q d' = d := by
    rw [← quotientLieHom_apply, quotientLieHom_quotientLieEquiv_symm]
  have key := (hI.identityComponent.map_of_le hSI).map_differential_of_geometricallyConnected
    (H := FiniteTypeCommHopfAlgCat.quotient H S) (geometricallyConnected_identityComponent _)
    (f := f ∘ₗ i) (fun e he y ↦ ?_) d' ⟨x, x.property⟩
  · have h1 := hval d' ⟨x, x.property⟩
    have h2 := Comodule.differential_corestrict N q d' (f x)
    rw [hd'] at h1 h2
    exact ((congrArg f (Subtype.ext h1)).symm.trans key).trans h2
  · have he' : derivationComp q e ∈ I.lieSubalgebra (B := k) := by
      rw [← lieSubalgebra_identityComponent]
      rw [mem_lieSubalgebra_iff] at he ⊢
      intro z hz
      have h0 : e (Ideal.Quotient.mkₐ k S.toIdeal z) = 0 :=
        he _ (mem_toIdeal.mpr (mem_map_of_mem q (mem_toIdeal.mp hz)))
      rw [← quotientLieHom_apply, quotientLieHom_apply_apply, h0]
      exact map_zero _
    exact (congrArg f (Subtype.ext (hval e y))).trans ((hf _ he' (i y)).trans
      (Comodule.differential_corestrict N q e (f (i y))).symm)

/-- **A linear map that commutes with the Lie algebra of a parabolic subgroup commutes with the Lie
algebra of the whole group**, for an affine group `G` of finite type over a field of characteristic
zero. Here `I` cuts out the parabolic subgroup, and `f` is a linear map between representations of
`G` of any dimension. The group `G` need not be connected. -/
theorem IsParabolic.map_differential (hI : IsParabolic k H.obj I) {f : M →ₗ[k] N}
    (hf : ∀ d ∈ I.lieSubalgebra (B := k), ∀ m, f (Comodule.differential (R := k) (H := H) d m) =
      Comodule.differential (R := k) (H := H) d (f m))
    (d : Derivation k H (Bialgebra.CounitAlgebra k H k)) (m : M) :
    f (Comodule.differential (R := k) (H := H) d m) =
      Comodule.differential (R := k) (H := H) d (f m) :=
  hI.map_differential_of_mapsTo (W := ⊤) (f := f.domRestrict ⊤) (fun _ _ _ _ ↦ Submodule.mem_top)
    (fun d hd m ↦ hf d hd m) (fun _ _ ↦ Submodule.mem_top) ⟨m, Submodule.mem_top⟩

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- **Lie's theorem for a smooth solvable subgroup.** Let `I` cut out a smooth, geometrically
connected and geometrically solvable subgroup `B` of an affine group of finite type over a field of
characteristic zero. Then a nonzero finite-dimensional subspace of a representation that is stable
under `Lie B` contains a nonzero vector that all brackets of elements of `Lie B` kill. -/
theorem IsBorelCandidate.exists_ne_zero_forall_differential_lie_eq_zero
    (hI : IsBorelCandidate k H I) {V : Submodule k M} [Module.Finite k V] (hV0 : V ≠ ⊥)
    (hV : ∀ z ∈ I.lieSubalgebra (B := k), ∀ v ∈ V,
      Comodule.differential (R := k) (H := H) z v ∈ V) :
    ∃ v ∈ V, v ≠ 0 ∧ ∀ x ∈ I.lieSubalgebra (B := k), ∀ y ∈ I.lieSubalgebra (B := k),
      Comodule.differential (R := k) (H := H) ⁅x, y⁆ v = 0 := by
  let L := I.lieSubalgebra (B := k)
  have : LieAlgebra.IsSolvable L := by
    have : Algebra.Smooth k (FiniteTypeCommHopfAlgCat.quotient H I) :=
      (smoothCommHopfAlgProperty_iff _).mp hI.smooth
    have := hI.geometricallySolvable.isSolvable_lieAlgebra
    exact (I.quotientLieEquiv (B := k)).surjective.lieAlgebra_isSolvable
  let ρ := (Comodule.differential (R := k) (H := H) (M := M)).comp L.incl
  let _ : LieRingModule L M := LieRingModule.compLieHom M ρ
  have : LieModule k L M := LieModule.compLieHom M ρ
  let V' : LieSubmodule k L M := { V with lie_mem := fun {z v} hv ↦ hV z z.property v hv }
  have : Module.Finite k V' := ‹Module.Finite k V›
  have : Nontrivial V' := (Submodule.nontrivial_iff_ne_bot (p := V)).mpr hV0
  obtain ⟨v, hv0, hv⟩ := exists_ne_zero_forall_lie_lie_eq_zero k L V'
  exact ⟨v, v.property, fun h ↦ hv0 (Subtype.ext h),
    fun x hx y hy ↦ congrArg Subtype.val (hv ⟨x, hx⟩ ⟨y, hy⟩)⟩

/-- **Commutation passes from the Lie algebra of a parabolic subgroup.** Let `G` be an affine group
of finite type over a field of characteristic zero, let `I` cut out a parabolic subgroup `P`, and
let `W` be a subspace of a representation of `G` that is stable under `Lie P`. If any two elements
of `Lie P` commute on `W`, then any two elements of `Lie G` that map `W` to itself commute on `W`.
-/
theorem IsParabolic.differential_comm_of_mapsTo (hI : IsParabolic k H.obj I) {W : Submodule k M}
    (hW : ∀ y ∈ I.lieSubalgebra (B := k), ∀ v ∈ W,
      Comodule.differential (R := k) (H := H) y v ∈ W)
    (hcomm : ∀ x ∈ I.lieSubalgebra (B := k), ∀ y ∈ I.lieSubalgebra (B := k), ∀ v ∈ W,
      Comodule.differential (R := k) (H := H) x (Comodule.differential (R := k) (H := H) y v) =
        Comodule.differential (R := k) (H := H) y (Comodule.differential (R := k) (H := H) x v))
    {d e : Derivation k H (Bialgebra.CounitAlgebra k H k)}
    (hd : ∀ v ∈ W, Comodule.differential (R := k) (H := H) d v ∈ W)
    (he : ∀ v ∈ W, Comodule.differential (R := k) (H := H) e v ∈ W) {v : M} (hv : v ∈ W) :
    Comodule.differential (R := k) (H := H) d (Comodule.differential (R := k) (H := H) e v) =
      Comodule.differential (R := k) (H := H) e (Comodule.differential (R := k) (H := H) d v) := by
  let ρ := Comodule.differential (R := k) (H := H) (M := M)
  -- An element `a` that commutes with `Lie P` on `W` commutes with every `z` that preserves `W`.
  have key (a z) (hz : ∀ v ∈ W, ρ z v ∈ W) (h : ∀ y ∈ I.lieSubalgebra (B := k), ∀ v ∈ W,
      ρ a (ρ y v) = ρ y (ρ a v)) (v : M) (hv : v ∈ W) : ρ a (ρ z v) = ρ z (ρ a v) :=
    hI.map_differential_of_mapsTo hW (f := (ρ a).domRestrict W)
      (fun y hy v ↦ h y hy v v.property) hz ⟨v, hv⟩
  -- First take `a ∈ Lie P` and `z = d`, then `a = d` and `z = e`.
  exact key d e he (fun y hy v hv ↦
    (key y d hd (fun x hx v hv ↦ hcomm y hy x hx v hv) v hv).symm) v hv

end CharZero

end TauCeti.HopfIdeal
