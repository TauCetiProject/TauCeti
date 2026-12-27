/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Gauge.Infinitesimal

/-!
# First-order deformations of a connection

Let `H` be a commutative Hopf algebra over `R`, the coordinate ring of an affine group `G`, let
`D` be an `R`-derivation of a commutative `R`-algebra `B`, and let `D + A` be a connection on the
trivial `G`-torsor over `B`, with `A` a tangent vector in `Lie(G)(B)`. Its **deformation complex**
is the two-term complex

`Lie(G)(B) → Lie(G)(B)`, `x ↦ ∇_ad x = x′ + [A, x]`,

given by the adjoint connection (`Derivation.adConnection`). This file identifies its first
cohomology with the first-order deformations of `D + A`.

A first-order deformation is a connection over the dual numbers `B[ε]`, with `D` extended
coefficientwise (`Derivation.mapCoeffsToDualNumber`), that reduces to `A` modulo `ε`, taken up to
the gauge action of the points of `G(B[ε])` over the identity. The tangent vectors over `B[ε]`
are exactly the sums `A + ε C` of tangent vectors over `B` (`Derivation.dualNumberTangentEquiv`),
so the lifts of `A` are the `A + ε C` with `C ∈ Lie(G)(B)` arbitrary
(`Derivation.dualNumberLifts`). The points of `G(B[ε])` over the identity are the `1 + ε x`
(`Derivation.mem_ker_mapValue_fstHom_iff`), and `1 + ε x` carries `A + ε C` to
`A + ε (C - ∇_ad x)` (`Derivation.pointGauge_dualNumberPoint_dualNumberTangentEquiv`). Hence two
lifts are gauge equivalent over the identity exactly when their first-order parts differ by an
element of the image of `∇_ad` (`Derivation.exists_mem_ker_pointGauge_eq_iff`), and taking the
first-order part identifies the first-order deformations with the cokernel of `∇_ad`
(`Derivation.deformationEquiv`). The kernel of `∇_ad`, the other cohomology group of the
deformation complex, is identified with the infinitesimal automorphisms of `D + A` by
`Derivation.kerAdConnectionMulEquivStabilizer`.

The cokernel depends only on the gauge class of `A`: for `g ∈ G(B)` the adjoint action of `g`
identifies the cokernel of the adjoint connection of `D + A` with that of its gauge transform
`D + g · A` (`Derivation.cokerAdConnectionEquiv`). The classification is compatible with this
identification: `g`, acting as a constant point of `G(B[ε])`, carries the lift `A + ε C` to the
lift `g · A + ε Ad g C` (`Derivation.pointGauge_mapValue_inlAlgHom_dualNumberTangentEquiv`), so it
acts on first-order deformations through `Ad g` on cokernels
(`Derivation.deformationEquiv_pointGauge_mapValue_inlAlgHom`).

For `B = R⸨t⸩` and `D = d/dt` this is the deformation complex of a connection `d + A dt` on the
punctured formal disc, over every coefficient ring `R`, nonreduced ones included. When the
cotangent space of `H` is finite projective, with dual `𝔤`, the tangent vectors with values in
`R⸨t⸩` are `𝔤⸨t⸩` (`Derivation.tangentScalarExtensionEquiv`), and the complex is
`[𝔤⸨t⸩ → 𝔤⸨t⸩ dt]`.

## Main definitions

* `Derivation.dualNumberLifts A`: the connections over `B[ε]` that reduce to `A` modulo `ε`.
* `Derivation.deformationSetoid D A`: gauge equivalence of lifts by points over the identity.
* `Derivation.deformationEquiv D A`: the first-order deformations of `D + A` are the cokernel of
  its adjoint connection.
* `Derivation.cokerAdConnectionEquiv D g A`: the adjoint action of `g` on the cokernels.

## Main results

* `Derivation.pointGauge_dualNumberPoint_eq_iff`: the point `1 + ε x` carries one lift of `A` to
  another exactly when `∇_ad x` is the difference of their first-order parts.
* `Derivation.exists_mem_ker_pointGauge_eq_iff`: two lifts of `A` are gauge equivalent over the
  identity exactly when their first-order parts differ by an element of the image of `∇_ad`.
* `Derivation.pointGauge_mapValue_inlAlgHom_dualNumberTangentEquiv`: a point `g ∈ G(B)` carries
  `A + ε C` to `g · A + ε Ad g C`.
* `Derivation.deformationEquiv_pointGauge_mapValue_inlAlgHom`: naturality of the classification
  for the gauge action of `G(B)`.

## References

* E. Frenkel, *Langlands correspondence for loop groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §1.2.4, (1.2-4), and §1.2.6, (1.2-7).
* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, §1.1, (1.2), and §4.3.
-/

public section

open TauCeti TrivSqZeroExt DualNumber

namespace Derivation

section Lifts

variable {R H B : Type*} [CommSemiring R] [CommSemiring H] [Bialgebra R H] [CommSemiring B]
  [Algebra R B]

variable (H) in
/-- The **lifts** of a tangent vector `A` over `B` to the dual numbers `B[ε]`: the tangent vectors
over `B[ε]` that reduce to `A` modulo `ε`. Read as connections, these are the first-order
deformations of `D + A` before gauge equivalence. -/
def dualNumberLifts (A : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    Set (Derivation R H (Bialgebra.CounitAlgebra R H B[ε])) :=
  {d | mapValue (fstHom R B B) d = A}

/-- A tangent vector over `B[ε]` lifts `A` exactly when its classical part is `A`. -/
@[simp]
theorem mem_dualNumberLifts_iff {A : Derivation R H (Bialgebra.CounitAlgebra R H B)}
    {d : Derivation R H (Bialgebra.CounitAlgebra R H B[ε])} :
    d ∈ dualNumberLifts H A ↔ mapValue (fstHom R B B) d = A :=
  Iff.rfl

/-- The lifts of `A` are the `A + ε C`, for `C` an arbitrary tangent vector over `B`. -/
theorem dualNumberTangentEquiv_mem_dualNumberLifts
    (A C : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    dualNumberTangentEquiv (A, C) ∈ dualNumberLifts H A :=
  mapValue_fstHom_dualNumberTangentEquiv (A, C)

/-- A lift of `A` is `A + ε C` for its first-order part `C`. -/
theorem dualNumberTangentEquiv_mapValueLinear_sndHom_of_mem_dualNumberLifts
    {A : Derivation R H (Bialgebra.CounitAlgebra R H B)}
    {d : Derivation R H (Bialgebra.CounitAlgebra R H B[ε])} (hd : d ∈ dualNumberLifts H A) :
    dualNumberTangentEquiv (A, mapValueLinear ((sndHom B B).restrictScalars R) d) = d := by
  rw [← hd, dualNumberTangentEquiv_mapValue_fstHom_mapValueLinear_sndHom]

end Lifts

section Deformation

variable {R H B : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [CommRing B] [Algebra R B]
  (D : Derivation R B B)

/-- **The infinitesimal gauge action on lifts.** The point `1 + ε x` carries the lift `A + ε C` of
`A` to the lift `A + ε C'` exactly when `∇_ad x = C - C'`, for the adjoint connection `∇_ad` of
`D + A`. -/
theorem pointGauge_dualNumberPoint_eq_iff {A : Derivation R H (Bialgebra.CounitAlgebra R H B)}
    {d d' : Derivation R H (Bialgebra.CounitAlgebra R H B[ε])} (hd : d ∈ dualNumberLifts H A)
    (hd' : d' ∈ dualNumberLifts H A) {x : Derivation R H (Bialgebra.CounitAlgebra R H B)} :
    D.mapCoeffsToDualNumber.pointGauge x.dualNumberPoint d = d' ↔
      D.adConnection A x = mapValueLinear ((sndHom B B).restrictScalars R) d -
        mapValueLinear ((sndHom B B).restrictScalars R) d' := by
  rw [← dualNumberTangentEquiv_mapValueLinear_sndHom_of_mem_dualNumberLifts hd,
    ← dualNumberTangentEquiv_mapValueLinear_sndHom_of_mem_dualNumberLifts hd',
    pointGauge_dualNumberPoint_dualNumberTangentEquiv, dualNumberTangentEquiv.injective.eq_iff,
    Prod.mk.injEq, and_iff_right rfl, mapValueLinear_sndHom_dualNumberTangentEquiv,
    mapValueLinear_sndHom_dualNumberTangentEquiv, sub_eq_iff_eq_add', eq_sub_iff_add_eq, eq_comm]

/-- **Gauge equivalence of first-order deformations.** Two lifts `A + ε C` and `A + ε C'` of `A`
are carried to one another by a point of `G(B[ε])` over the identity exactly when `C - C'` lies
in the image of the adjoint connection `∇_ad` of `D + A`. -/
theorem exists_mem_ker_pointGauge_eq_iff {A : Derivation R H (Bialgebra.CounitAlgebra R H B)}
    {d d' : Derivation R H (Bialgebra.CounitAlgebra R H B[ε])} (hd : d ∈ dualNumberLifts H A)
    (hd' : d' ∈ dualNumberLifts H A) :
    (∃ g ∈ (AlgHom.mapValue (H := H) (fstHom R B B)).ker,
        D.mapCoeffsToDualNumber.pointGauge g d = d') ↔
      mapValueLinear ((sndHom B B).restrictScalars R) d -
          mapValueLinear ((sndHom B B).restrictScalars R) d' ∈
        LinearMap.range (D.adConnection A) := by
  simp only [mem_ker_mapValue_fstHom_iff, exists_exists_eq_and, LinearMap.mem_range,
    D.pointGauge_dualNumberPoint_eq_iff hd hd']

/-- **Gauge equivalence of first-order deformations** of `D + A`: two lifts of `A` to `B[ε]` are
equivalent when a point of `G(B[ε])` over the identity carries one to the other. It is the orbit
relation of the gauge action (`Derivation.pointGaugeMulAction`) of the points over the identity,
restricted to the lifts. Its classes are the first-order deformations of the connection
`D + A`. -/
noncomputable def deformationSetoid (A : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    Setoid (dualNumberLifts H A) :=
  letI := D.mapCoeffsToDualNumber.pointGaugeMulAction (H := H)
  Setoid.comap Subtype.val (MulAction.orbitRel (AlgHom.mapValue (H := H) (fstHom R B B)).ker _)

/-- Two lifts are equivalent exactly when a point of `G(B[ε])` over the identity carries the
first to the second. -/
theorem deformationSetoid_apply {A : Derivation R H (Bialgebra.CounitAlgebra R H B)}
    {d d' : dualNumberLifts H A} :
    D.deformationSetoid A d d' ↔ ∃ g ∈ (AlgHom.mapValue (H := H) (fstHom R B B)).ker,
      D.mapCoeffsToDualNumber.pointGauge g d = d' := by
  let := D.mapCoeffsToDualNumber.pointGaugeMulAction (H := H)
  rw [deformationSetoid, Setoid.comap_rel, Setoid.comm', MulAction.orbitRel_apply,
    MulAction.mem_orbit_iff]
  simp only [Subtype.exists, exists_prop, Subgroup.mk_smul, pointGauge_smul_def]

/-- **First-order deformations are the cokernel of the adjoint connection.** Taking the
first-order part `C` of a lift `A + ε C` identifies the first-order deformations of the
connection `D + A`, the lifts of `A` to `B[ε]` up to gauge equivalence by points over the
identity, with the cokernel of `∇_ad`, the first cohomology of the deformation complex. -/
noncomputable def deformationEquiv (A : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    Quotient (D.deformationSetoid A) ≃
      Derivation R H (Bialgebra.CounitAlgebra R H B) ⧸ LinearMap.range (D.adConnection A) :=
  -- The gauge equivalence is the kernel of the first-order part, followed into the cokernel.
  (Quotient.congrRight fun d d' => D.deformationSetoid_apply.trans <|
      (D.exists_mem_ker_pointGauge_eq_iff d.property d'.property).trans
        (Submodule.Quotient.eq _).symm).trans
    (Setoid.quotientKerEquivOfSurjective
      (fun d : dualNumberLifts H A =>
        Submodule.Quotient.mk (p := LinearMap.range (D.adConnection A))
          (mapValueLinear ((sndHom B B).restrictScalars R) d.val))
      (Submodule.Quotient.mk_surjective _ |>.forall.mpr fun C =>
        ⟨⟨_, dualNumberTangentEquiv_mem_dualNumberLifts A C⟩, by simp⟩))

/-- The class of a lift is the class of its first-order part. -/
@[simp]
theorem deformationEquiv_mk {A : Derivation R H (Bialgebra.CounitAlgebra R H B)}
    (d : dualNumberLifts H A) :
    D.deformationEquiv A ⟦d⟧ =
      Submodule.Quotient.mk (mapValueLinear ((sndHom B B).restrictScalars R) d.val) :=
  (rfl)

/-- The deformation with first-order part `C` is the class of the lift `A + ε C`. -/
@[simp]
theorem deformationEquiv_symm_mk {A : Derivation R H (Bialgebra.CounitAlgebra R H B)}
    (C : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    (D.deformationEquiv A).symm (Submodule.Quotient.mk C) =
      ⟦⟨dualNumberTangentEquiv (A, C), dualNumberTangentEquiv_mem_dualNumberLifts A C⟩⟧ := by
  rw [Equiv.symm_apply_eq, deformationEquiv_mk, mapValueLinear_sndHom_dualNumberTangentEquiv]

/-- **Gauge invariance of the first cohomology of the deformation complex.** For a point
`g ∈ G(B)`, the adjoint action of `g` induces an isomorphism from the cokernel of the adjoint
connection of `D + A` onto that of its gauge transform `D + g · A`. -/
noncomputable def cokerAdConnectionEquiv (g : WithConv (H →ₐ[R] B))
    (A : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    (Derivation R H (Bialgebra.CounitAlgebra R H B) ⧸ LinearMap.range (D.adConnection A)) ≃ₗ[R]
      Derivation R H (Bialgebra.CounitAlgebra R H B) ⧸
        LinearMap.range (D.adConnection (D.pointGauge g A)) :=
  let e := (LinearMap.GeneralLinearGroup.toLinearEquiv ((adRepresentation B).asGroupHom
    ((Bialgebra.CounitAlgebra.pointsMulEquiv R H B).symm g))).restrictScalars R
  Submodule.Quotient.equiv _ _ e <| by
    -- `Ad g` intertwines the two adjoint connections, and it is onto.
    have he : (e : _ →ₗ[R] _) ∘ₗ D.adConnection A = D.adConnection (D.pointGauge g A) ∘ₗ e :=
      LinearMap.ext fun x => by
        simp [e, Representation.asGroupHom_apply, adConnection_pointGauge_adDerivation]
    rw [← LinearMap.range_comp, he, LinearMap.range_comp_of_range_eq_top _ e.range]

/-- The isomorphism of cokernels is induced by the adjoint action `x ↦ Ad g x`. -/
@[simp]
theorem cokerAdConnectionEquiv_mk (g : WithConv (H →ₐ[R] B))
    (A x : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    D.cokerAdConnectionEquiv g A (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk
        (adDerivation B ((Bialgebra.CounitAlgebra.pointsMulEquiv R H B).symm g) x) := by
  simp [cokerAdConnectionEquiv, Representation.asGroupHom_apply]

/-- **The gauge action of `G(B)` on first-order deformations.** A point `g ∈ G(B)`, read as a
constant point of `G(B[ε])`, carries the lift `A + ε C` of `A` to the lift `g · A + ε Ad g C` of
the gauge transform `g · A`. -/
theorem pointGauge_mapValue_inlAlgHom_dualNumberTangentEquiv (g : WithConv (H →ₐ[R] B))
    (A C : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    D.mapCoeffsToDualNumber.pointGauge (AlgHom.mapValue (inlAlgHom R B B) g)
        (dualNumberTangentEquiv (A, C)) =
      dualNumberTangentEquiv (D.pointGauge g A,
        adDerivation B ((Bialgebra.CounitAlgebra.pointsMulEquiv R H B).symm g) C) := by
  -- The classical part transforms by naturality of the gauge action along `B → B[ε]`.
  have hA := D.mapValue_pointGauge (inlAlgHom R B B) D.mapCoeffsToDualNumber
    (fun b => mapCoeffsToDualNumber_inl D b) g A
  -- The first-order part transforms by the adjoint action, by naturality along `B → B[ε]`.
  have hC := mapValue_adDerivation (inlAlgHom R B B)
    ((Bialgebra.CounitAlgebra.pointsMulEquiv R H B).symm g) C
  rw [Bialgebra.CounitAlgebra.mapValue_pointsMulEquiv_symm_apply] at hC
  simp only [pointGauge_def] at hA ⊢
  rw [dualNumberTangentEquiv_apply, dualNumberTangentEquiv_apply, hA, hC]
  -- `Ad` of a point is linear, so it acts on `A + ε C` termwise.
  simp only [← adRepresentation_apply, map_add, LinearMap.map_smul]
  abel

/-- A point `g ∈ G(B)` carries the lifts of `A` to the lifts of its gauge transform `g · A`. -/
theorem pointGauge_mapValue_inlAlgHom_mem_dualNumberLifts (g : WithConv (H →ₐ[R] B))
    {A : Derivation R H (Bialgebra.CounitAlgebra R H B)}
    {d : Derivation R H (Bialgebra.CounitAlgebra R H B[ε])} (hd : d ∈ dualNumberLifts H A) :
    D.mapCoeffsToDualNumber.pointGauge (AlgHom.mapValue (inlAlgHom R B B) g) d ∈
      dualNumberLifts H (D.pointGauge g A) := by
  rw [← dualNumberTangentEquiv_mapValueLinear_sndHom_of_mem_dualNumberLifts hd,
    pointGauge_mapValue_inlAlgHom_dualNumberTangentEquiv]
  exact dualNumberTangentEquiv_mem_dualNumberLifts _ _

/-- **Naturality of the classification of first-order deformations.** The gauge action of a
point `g ∈ G(B)` on lifts corresponds, on cokernels of the adjoint connections, to the
isomorphism `Derivation.cokerAdConnectionEquiv` induced by `Ad g`. -/
theorem deformationEquiv_pointGauge_mapValue_inlAlgHom (g : WithConv (H →ₐ[R] B))
    {A : Derivation R H (Bialgebra.CounitAlgebra R H B)} (d : dualNumberLifts H A) :
    D.deformationEquiv (D.pointGauge g A)
        ⟦⟨D.mapCoeffsToDualNumber.pointGauge (AlgHom.mapValue (inlAlgHom R B B) g) d,
          D.pointGauge_mapValue_inlAlgHom_mem_dualNumberLifts g d.property⟩⟧ =
      D.cokerAdConnectionEquiv g A (D.deformationEquiv A ⟦d⟧) := by
  obtain ⟨d, hd⟩ := d
  simp only [deformationEquiv_mk, cokerAdConnectionEquiv_mk]
  conv_lhs => rw [← dualNumberTangentEquiv_mapValueLinear_sndHom_of_mem_dualNumberLifts hd,
    pointGauge_mapValue_inlAlgHom_dualNumberTangentEquiv,
    mapValueLinear_sndHom_dualNumberTangentEquiv]

end Deformation

end Derivation
