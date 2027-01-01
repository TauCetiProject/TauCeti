/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Representability
public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Connected.GroupScheme
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Comodule
public import TauCeti.Algebra.AlgebraicGroup.Representation.Differential
import TauCeti.Algebra.AlgebraicGroup.Borel.Tangent
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Weights
import TauCeti.Algebra.AlgebraicGroup.Dynamic.WeightFiltration.Faithful
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Adjoint.Stabilizer
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Smooth.LieAlgebra
import TauCeti.Algebra.AlgebraicGroup.Reductive.CocharacterLattice
import TauCeti.Algebra.AlgebraicGroup.Representation.Kernel
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.Algebra.AlgebraicGroup.Tangent.Representation.Equivariance
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Split
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Connected
import TauCeti.Algebra.AlgebraicGroup.Unipotent.GeometricPoints
import TauCeti.Algebra.AlgebraicGroup.Unipotent.LocallyNilpotent
import TauCeti.Algebra.Lie.Faithful
import TauCeti.Algebra.Lie.TraceForm
import TauCeti.Algebra.Lie.TraceForm.Normalizer

/-!
# The Borel–Tits theorem in characteristic zero

Let `G` be an affine group of finite type over an algebraically closed field `k` of characteristic
zero, and suppose that its identity component `G⁰` is reductive. Let `U` be a unipotent closed
subgroup of `G`; it is connected, as the characteristic is zero. This file constructs a cocharacter
`λ` of `G` such that

* `U` is contained in the dynamic unipotent subgroup `U(λ)`;
* every `g` in `G(k)` which normalizes `U` lies in the dynamic parabolic subgroup `P(λ)`.

For connected `G` this is a theorem of Borel and Tits, valid over every perfect field. In
characteristic zero there is a direct proof which works for disconnected `G` as well.

## Proof

Let `V` be a faithful representation of `G`, and let `B x y = tr (x y)` be its trace form on
`Lie G = Lie G⁰`, which is nondegenerate. The normalizer of `U` in `G(k)` acts on `Lie G` by
automorphisms which are implemented on `V`.

* Let `𝔲` be maximal among the subalgebras of `Lie G` which contain `Lie U`, act nilpotently on `V`
  and are stable under the normalizer of `U`. By
  `LinearMap.BilinForm.Nondegenerate.exists_le_mem_iff_forall_mem_normalizer` it satisfies
  `𝔲 = N(𝔲)^⊥` and `N(𝔲) = 𝔲^⊥`.
* By `TauCeti.HopfIdeal.exists_splitMaximalTorus_trace_differential_mul_eq_zero` there is a maximal
  torus `T` of `G⁰` such that `Lie T` is orthogonal to `𝔲`. So `Lie T` normalizes `𝔲`.
* By `TauCeti.IsCocharacterLattice.exists_le_iSup_eigenspace_forall_mem` there is a cocharacter `λ`
  of `T` such that `𝔲` has positive degree for `λ`, and such that the filtration of `V` by the
  weights of `λ` is stable under the normalizer of `U`. The first property gives `U ⊆ U(λ)`. The
  second one gives the assertion on the normalizer, since `P(λ)` is the stabilizer of the
  filtration.

## Main results

* `TauCeti.exists_unipotentDefiningHopfIdeal_le_forall_mem_parabolic`: the existence of `λ`.

## References

* A. Borel, J. Tits, *Éléments unipotents et sous-groupes paraboliques de groupes réductifs. I*,
  Invent. Math. 12 (1971), 95–104.
-/

public section

open LieAlgebra LieModule Module TauCeti

namespace TauCeti

universe u

variable {k : Type u} [Field k]
  {H : FiniteTypeCommHopfAlgCat.{u, u} k}

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The Lie algebra of an affine group. -/
local notation "𝔤" => Derivation k H (Bialgebra.CounitAlgebra k H k)

variable {V : Type u} [AddCommGroup V] [Module k V] [Comodule k H V]

/-- The representation of `Lie G` on `V` obtained by differentiating the action of `G`. -/
@[instance_reducible]
private noncomputable def lieRingModule : LieRingModule 𝔤 V :=
  LieRingModule.compLieHom V (Comodule.differential (R := k) (H := H) (M := V))

attribute [local instance] lieRingModule

private theorem lieModule : LieModule k 𝔤 V :=
  LieModule.compLieHom V (Comodule.differential (R := k) (H := H) (M := V))

attribute [local instance] lieModule

private theorem toEnd_eq : toEnd k 𝔤 V = Comodule.differential (R := k) (H := H) (M := V) :=
  LieModule.toEnd_compLieHom_moduleEnd _

private theorem lie_eq (d : 𝔤) (v : V) :
    ⁅d, v⁆ = Comodule.differential (R := k) (H := H) (M := V) d v :=
  LinearMap.congr_fun (LieHom.congr_fun toEnd_eq d) v

variable [IsAlgClosed k] [CharZero k]

/-- Let `G` be connected reductive and let `V` be a faithful representation. For a set `A` of
automorphisms of `Lie G` implemented on `V`, and a nilpotently acting subalgebra `U` stable under
`A`, there is a cocharacter `λ` of `G` such that `U` is contained in `Lie U(λ)`, and such that every
automorphism of `V` which implements an element of `A` preserves the filtration of `V` by the
weights of `λ`. -/
private theorem exists_cocharacter_le_lieSubalgebra_unipotentDefiningHopfIdeal
    (hH : reductiveCommHopfAlgProperty k H)
    (hV : Comodule.IsFaithful (k := k) (H := H) (V := V)) {A : Set (𝔤 ≃ₗ⁅k⁆ 𝔤)}
    (hA : ∀ φ ∈ A, ∃ g : V ≃ₗ[k] V, ∀ x v, Comodule.differential (R := k) (H := H) (M := V) (φ x)
      (g v) = g (Comodule.differential (R := k) (H := H) (M := V) x v))
    {U : LieSubalgebra k 𝔤}
    (hU : ∀ x ∈ U, IsNilpotent (Comodule.differential (R := k) (H := H) (M := V) x))
    (hAU : ∀ φ ∈ A, ∀ x ∈ U, φ x ∈ U) :
    ∃ l : H →ₐc[k] LaurentPolynomial k, U ≤ l.unipotentDefiningHopfIdeal.lieSubalgebra (B := k) ∧
      ∀ φ ∈ A, ∀ g : V ≃ₗ[k] V, (∀ x v, Comodule.differential (R := k) (H := H) (M := V) (φ x)
          (g v) = g (Comodule.differential (R := k) (H := H) (M := V) x v)) →
        ∀ n, ∀ v ∈ l.weightFiltration V n, g v ∈ l.weightFiltration V n := by
  have := hV.finite
  have : IsFaithful k 𝔤 V :=
    (LieModule.isFaithful_compLieHom_moduleEnd_iff _).mpr hV.differential_injective
  have hsup {r : ℕ} (T : SplitMaximalTorus k H.obj r) (y) : ⨆ n : ℤ, (toEnd k 𝔤 V
      (BialgHom.cocharacterTangent (X := ULift.{u} (Fin r) →₀ ℤ)
        T.coordinateMap.hom y)).eigenspace (n : k) = ⊤ := by
    rw [toEnd_eq]
    exact BialgHom.iSup_eigenspace_cocharacterTangent_eq_top _ V y
  have hB : (traceForm k 𝔤 V).Nondegenerate := by
    obtain ⟨r, ⟨T⟩⟩ := SplitMaximalTorus.exists_nonempty_of_isAlgClosed (k := k) (H := H.obj)
    exact (T.isCocharacterLattice_cocharacterTangent hH).nondegenerate_traceForm (hsup T)
  simp only [← lie_eq] at hA ⊢
  obtain ⟨U', hUU', hU', hAU', h₁, h₂⟩ := hB.exists_le_mem_iff_forall_mem_normalizer
    (fun φ hφ ↦ let ⟨g, hg⟩ := hA φ hφ; g.traceForm_apply_apply_of_forall_lie_eq hg)
    (by rwa [toEnd_eq]) hAU
  rw [toEnd_eq] at hU'
  obtain ⟨r, T, hT⟩ := HopfIdeal.exists_splitMaximalTorus_trace_differential_mul_eq_zero hV hU'
  obtain ⟨y, hy, hg⟩ :=
    (T.isCocharacterLattice_cocharacterTangent hH).exists_le_iSup_eigenspace_forall_mem (hsup T)
      (fun y ↦ (h₂ _).mpr fun u hu ↦ by
        rw [traceForm_comm, traceForm_apply_apply, toEnd_eq, ← End.mul_eq_comp]
        exact hT u hu y) h₁
  let l := BialgHom.cocharacter (X := Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) T.coordinateMap.hom
    (AddMonoidHom.toMultiplicative y.toAddMonoidHom)
  have hl (n : ℤ) : l.weightFiltration V n = ⨆ (m : ℤ) (_ : n ≤ m), (toEnd k 𝔤 V
      (BialgHom.cocharacterTangent (X := ULift.{u} (Fin r) →₀ ℤ)
        T.coordinateMap.hom y)).eigenspace (m : k) := by
    rw [toEnd_eq, BialgHom.weightFiltration_def]
    simp only [l, BialgHom.cocharacterWeightSpace_eq_eigenspace_cocharacterTangent]
  refine ⟨l, hUU'.trans fun x hx ↦ ?_, fun φ hφ g hφg n v hv ↦ ?_⟩
  · rw [← LieSubalgebra.mem_toSubmodule,
      BialgHom.lieSubalgebra_unipotentDefiningHopfIdeal_eq_iSup_eigenspace,
      ← BialgHom.cocharacterTangent_eq_derivationComp]
    exact hy hx
  · rw [hl] at hv ⊢
    exact hg φ g hφg (hAU' φ hφ) n v hv

section IdentityComponent

/-- The restriction of the representation `V` of `G` to the identity component. -/
@[instance_reducible]
private noncomputable def identityComponentComodule :
    Comodule k (FiniteTypeCommHopfAlgCat.identityComponent H) V :=
  Comodule.Corestrict (CommHopfAlgCat.mkQuotient H.obj
    HopfAlgebra.identityComponentHopfIdeal).hom.toCoalgHom

attribute [local instance] identityComponentComodule

omit [IsAlgClosed k] [CharZero k] in
/-- The differential of the restriction of `V` to the identity component, in terms of the
isomorphism of its Lie algebra with that of `G`. -/
private theorem differential_identityComponentLieEquiv (x) :
    Comodule.differential (R := k) (H := H) (M := V) (H.identityComponentLieEquiv k x) =
      Comodule.differential (R := k) (H := FiniteTypeCommHopfAlgCat.identityComponent H)
        (M := V) x := by
  rw [H.identityComponentLieEquiv_apply, ← CommHopfAlgCat.hom_mkQuotient]
  exact (LinearMap.ext fun v ↦ Comodule.differential_corestrict V (CommHopfAlgCat.mkQuotient H.obj
    HopfAlgebra.identityComponentHopfIdeal).hom x v).symm

/-- The automorphism of the Lie algebra of the identity component induced by the adjoint action of a
rational point of `G`. -/
private noncomputable def adIdentityComponent (g : WithConv (H →ₐ[k] k)) :=
  ((H.identityComponentLieEquiv k).trans (Derivation.adDerivationLieEquiv k
    ((Bialgebra.CounitAlgebra.pointsMulEquiv k H k).symm g))).trans
      (H.identityComponentLieEquiv k).symm

omit [IsAlgClosed k] [CharZero k] in
private theorem identityComponentLieEquiv_adIdentityComponent (g : WithConv (H →ₐ[k] k)) (x) :
    H.identityComponentLieEquiv k (adIdentityComponent g x) = Derivation.adDerivationLieEquiv k
      ((Bialgebra.CounitAlgebra.pointsMulEquiv k H k).symm g)
        (H.identityComponentLieEquiv k x) := by
  rw [adIdentityComponent, LieEquiv.trans_apply, LieEquiv.apply_symm_apply, LieEquiv.trans_apply]

omit [IsAlgClosed k] [CharZero k] in
/-- The automorphism `adIdentityComponent g` is implemented on `V` by the action of `g`. -/
private theorem differential_adIdentityComponent (g : WithConv (H →ₐ[k] k)) (x) (v : V) :
    Comodule.differential (R := k) (H := FiniteTypeCommHopfAlgCat.identityComponent H) (M := V)
        (adIdentityComponent g x) (Comodule.basePointsAction V g v) =
      Comodule.basePointsAction V g (Comodule.differential (R := k)
        (H := FiniteTypeCommHopfAlgCat.identityComponent H) (M := V) x v) := by
  rw [← differential_identityComponentLieEquiv, ← differential_identityComponentLieEquiv,
    identityComponentLieEquiv_adIdentityComponent, Comodule.basePointsAction_apply,
    Comodule.basePointsAction_apply, Derivation.adDerivationLieEquiv_apply]
  exact (LinearMap.congr_fun (Comodule.basePointsRepresentation_mul_differential g _) v).symm

/-- **The Borel–Tits theorem in characteristic zero.** Let `G` be an affine group of finite type
over an algebraically closed field of characteristic zero, with reductive identity component. For
every unipotent closed subgroup `U` of `G`, cut out by the Hopf ideal `I`, there is a cocharacter
`λ` of `G` such that `U` is contained in `U(λ)` and the normalizer of `U` in `G(k)` is contained in
`P(λ)(k)`. -/
theorem exists_unipotentDefiningHopfIdeal_le_forall_mem_parabolic
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.identityComponent H))
    {I : HopfIdeal k H}
    (hunip : unipotentCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H I).obj) :
    ∃ l : H →ₐc[k] LaurentPolynomial k, l.unipotentDefiningHopfIdeal ≤ I ∧
      ∀ g : WithConv (H →ₐ[k] k), I.conjugate g = I → g ∈ Cocharacter.parabolic k l := by
  obtain ⟨V, hV⟩ := Comodule.exists_isFaithful (k := k) (H := H)
  have := hV.finite
  -- Restrict `V` to the identity component, whose Lie algebra is that of `G`.
  let q : H →ₐc[k] FiniteTypeCommHopfAlgCat.identityComponent H :=
    (CommHopfAlgCat.mkQuotient H.obj HopfAlgebra.identityComponentHopfIdeal).hom
  have hq : Function.Surjective q := CommHopfAlgCat.mkQuotient_surjective _ _
  let e := H.identityComponentLieEquiv k
  have he (x) : e x = derivationComp (B := k) q x := by
    rw [H.identityComponentLieEquiv_apply, ← CommHopfAlgCat.hom_mkQuotient]
  let U := (I.lieSubalgebra (B := k)).comap e.toLieHom
  have hU (x) : x ∈ U ↔ e x ∈ I.lieSubalgebra (B := k) := by
    rw [LieSubalgebra.mem_comap, LieEquiv.coe_toLieHom]
  -- Apply the connected case to `Lie U` and the adjoint action of the normalizer of `U`.
  obtain ⟨l, hl, hlg⟩ := exists_cocharacter_le_lieSubalgebra_unipotentDefiningHopfIdeal hH
    (Comodule.isFaithful_corestrict_of_surjective q hq hV)
    (A := {φ | ∃ g, I.conjugate g = I ∧ φ = adIdentityComponent g}) (U := U)
    (by rintro _ ⟨g, -, rfl⟩; exact ⟨_, differential_adIdentityComponent g⟩)
    (fun x hx ↦ by
      rw [← differential_identityComponentLieEquiv]
      exact hunip.isNilpotent_differential_of_mem_lieSubalgebra V ((hU x).mp hx))
    (by
      rintro _ ⟨g, hg, rfl⟩ x hx
      rw [hU, identityComponentLieEquiv_adIdentityComponent]
      simpa only [Algebra.ofId_self, AlgHom.mapValue_id, MonoidHom.id_apply] using
        HopfIdeal.adDerivationLieEquiv_mem_lieSubalgebra hg.ge ((hU x).mp hx))
  -- Groups of finite type in characteristic zero are smooth, and smooth unipotent ones connected.
  have hconn := ((smoothUnipotentCommHopfAlgProperty_iff_smooth_and_unipotent _).mpr
    ⟨(smoothCommHopfAlgProperty_iff _).mp (smoothCommHopfAlgProperty_of_charZero k _),
      hunip⟩).geometricallyConnected
  refine ⟨l.comp q, HopfIdeal.le_of_lieSubalgebra_le_of_geometricallyConnected hconn
    fun x hx ↦ ?_, fun g hg ↦ ?_⟩
  · -- As `U` is connected, it suffices to compare Lie algebras.
    have hx' := hl ((hU (e.symm x)).mpr (by rwa [e.apply_symm_apply]))
    rw [← e.apply_symm_apply x, he]
    refine (BialgHom.derivationComp_mem_lieSubalgebra_unipotentDefiningHopfIdeal_iff
      (fun a b hab ↦ e.injective ?_) l).mpr hx'
    rw [LieEquiv.coe_toLieHom, he, he, hab]
  · -- The parabolic subgroup is the stabilizer of the weight filtration of `V`.
    refine (hV.mem_parabolic_iff_mapsTo_basePointsRepresentation_weightFiltration _).mpr
      fun n v hv ↦ ?_
    rw [SetLike.mem_coe, ← BialgHom.weightFiltration_corestrict] at hv ⊢
    rw [← Comodule.basePointsAction_apply]
    exact hlg _ ⟨g, hg, rfl⟩ _ (differential_adIdentityComponent g) n v hv

end IdentityComponent

end TauCeti
