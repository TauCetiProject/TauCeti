/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Parabolic.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.Stabilizer
public import TauCeti.Algebra.AlgebraicGroup.Representation.VectorStabilizer
import TauCeti.Algebra.AlgebraicGroup.Parabolic.Coinvariants
import TauCeti.Algebra.AlgebraicGroup.Parabolic.IdentityComponent
import TauCeti.Algebra.AlgebraicGroup.Parabolic.Subgroup
import TauCeti.Algebra.AlgebraicGroup.Representation.Coinvariants
import TauCeti.Algebra.AlgebraicGroup.Representation.ConstantCoinvariants
import TauCeti.Algebra.AlgebraicGroup.Representation.Stabilizer.BaseChange

/-!
# Equivariance for a parabolic subgroup

Let `P` be a parabolic subgroup of a smooth geometrically connected affine group `G` over a field
`k`. Since `G/P` is proper and connected, every function on `G` that is invariant under right
translation by `P` is constant (`TauCeti.HopfIdeal.IsParabolic.coinvariants_eq_bot`). Hence a vector
of a representation of `G` that is fixed by `P` is fixed by `G`, and a linear map between
representations of `G` that commutes with `P` commutes with `G`. Both hold for every closed subgroup
with only constant invariant functions
(`TauCeti.Algebra.AlgebraicGroup.Representation.ConstantCoinvariants`).

In characteristic zero this can be read on Lie algebras: a linear map that commutes with `Lie P`
commutes with `Lie G`. This has a form for a subspace `W` of a representation `M` of an arbitrary
affine group `G` of finite type, when `W` is stable under `Lie P` but not necessarily under `G`. A
linear map from `W` to a representation of `G` that commutes with `Lie P` commutes with every
element of `Lie G` that preserves `W`. For the proof, the statement above is applied to the identity
component of the stabilizer of `W`, in which the identity component of `P` is again parabolic.

In Hopf coordinates the order is reversed: `J ≤ I` says that the subgroup cut out by `J` contains
the subgroup cut out by `I`, and `I = ⊥` says that it is the whole group.

## Main declarations

* `TauCeti.HopfIdeal.IsParabolic.stabilizerHopfIdeal_eq_bot`: a vector fixed by a parabolic subgroup
  is fixed by `G`.
* `TauCeti.HopfIdeal.IsParabolic.map_coact`: a linear map that commutes with a parabolic subgroup
  commutes with `G`.
* `TauCeti.HopfIdeal.IsParabolic.map_differential`: the infinitesimal version, in characteristic
  zero.
* `TauCeti.HopfIdeal.IsParabolic.map_differential_of_mapsTo`: the infinitesimal version for a linear
  map on a subspace stable under the Lie algebra of a parabolic subgroup.
* `TauCeti.HopfIdeal.IsParabolic.differential_comm_of_mapsTo`: if `Lie P` acts on a subspace by
  commuting operators, then so do the elements of `Lie G` that preserve the subspace.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §11.
* J. E. Humphreys, *Linear Algebraic Groups*, GTM 21 (1975), §21.
* J. S. Milne, *Algebraic Groups* (2017), Chapter 17.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.HopfIdeal

universe u v w

section Smooth

variable {k : Type u} [Field k] {H : CommHopfAlgCat.{u} k} [Algebra.Smooth k H]
  {I : HopfIdeal k H} {M : Type v} [AddCommGroup M] [Module k M] [Comodule k H M]
  {N : Type w} [AddCommGroup N] [Module k N] [Comodule k H N]

/-- **A vector fixed by a parabolic subgroup is fixed by the whole group.** Here `G` is a smooth
geometrically connected affine group over a field, `I` cuts out the parabolic subgroup, and `m` is a
vector of a representation of `G` of any dimension. -/
theorem IsParabolic.stabilizerHopfIdeal_eq_bot (hI : IsParabolic k H I)
    (hH : geometricallyConnectedCommHopfAlgProperty k H) {m : M}
    (hm : Comodule.stabilizerHopfIdeal k H m ≤ I) :
    Comodule.stabilizerHopfIdeal k H m = ⊥ := by
  rw [Comodule.stabilizerHopfIdeal_eq_bot_iff,
    coact_eq_tmul_one_iff_of_coinvariants_eq_bot (hI.coinvariants_eq_bot hH),
    I.quotient_coact_eq_tmul_one_iff]
  exact fun ψ ↦ sub_eq_zero.mp ((Ideal.Quotient.mk I.toIdeal).map_sub _ _ ▸
    Ideal.Quotient.eq_zero_iff_mem.mpr ((Comodule.stabilizerHopfIdeal_le_iff m I).mp hm ψ))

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
        Comodule.coact (R := k) (C := H) ∘ₗ f :=
  map_coact_of_coinvariants_eq_bot (hI.coinvariants_eq_bot hH) hf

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
  -- The identity component of the parabolic subgroup is parabolic and has the same Lie algebra.
  exact map_differential_of_coinvariants_eq_bot (hI.identityComponent.coinvariants_eq_bot hH)
    I.geometricallyConnected_identityComponent (by rwa [lieSubalgebra_identityComponent]) d m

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
  let i : W' →ₗ[k] W :=
    (SMulMemClass.subtype W').codRestrict W fun y ↦ by
      rw [SMulMemClass.subtype_apply]
      exact Subcomodule.mem_ofSubmodule.mp y.property
  have hi (y : W') : i y = ⟨y, Subcomodule.mem_ofSubmodule.mp y.property⟩ :=
    Subtype.ext (by rw [LinearMap.codRestrict_apply, SMulMemClass.subtype_apply])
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
  let x' : W' := ⟨x, Subcomodule.mem_ofSubmodule.mpr x.property⟩
  have key := (hI.identityComponent.map_of_le hSI).map_differential_of_geometricallyConnected
    (H := FiniteTypeCommHopfAlgCat.quotient H S) (geometricallyConnected_identityComponent _)
    (f := f ∘ₗ i) (fun e he y ↦ ?_) d' x'
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, hi, hi,
      Comodule.differential_corestrict N q d', hd'] at key
    simpa only [hval, hd'] using key
  · have he' : derivationComp q e ∈ I.lieSubalgebra (B := k) := by
      rwa [lieSubalgebra_map, LieSubalgebra.mem_comap, derivationCompLieHom_apply,
        lieSubalgebra_identityComponent] at he
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hi, hi,
      Comodule.differential_corestrict N q e, ← hf _ he']
    simp only [hval]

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
    (fun d hd m ↦ by simpa only [LinearMap.domRestrict_apply] using hf d hd m)
    (fun _ _ ↦ Submodule.mem_top) ⟨m, Submodule.mem_top⟩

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
      ρ a (ρ y v) = ρ y (ρ a v)) (v : M) (hv : v ∈ W) : ρ a (ρ z v) = ρ z (ρ a v) := by
    simpa only [LinearMap.domRestrict_apply] using
      hI.map_differential_of_mapsTo hW (f := (ρ a).domRestrict W)
        (fun y hy v ↦ by simpa only [LinearMap.domRestrict_apply] using h y hy v v.property)
        hz ⟨v, hv⟩
  -- First take `a ∈ Lie P` and `z = d`, then `a = d` and `z = e`.
  exact key d e he (fun y hy v hv ↦
    (key y d hd (fun x hx v hv ↦ hcomm y hy x hx v hv) v hv).symm) v hv

end CharZero

end TauCeti.HopfIdeal
