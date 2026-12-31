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
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.Differential
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.Containment
import TauCeti.Algebra.AlgebraicGroup.Borel.Existence
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Weights
import TauCeti.Algebra.AlgebraicGroup.Dynamic.WeightFiltration.Faithful
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Adjoint.Stabilizer
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent.Hull
import TauCeti.Algebra.AlgebraicGroup.Reductive.CocharacterLattice
import TauCeti.Algebra.AlgebraicGroup.Representation.Kernel
import TauCeti.Algebra.AlgebraicGroup.Solvable.Tangent
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Split
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Connected
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Exponential
import TauCeti.Algebra.Lie.Faithful
import TauCeti.Algebra.Lie.Solvable.Derived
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
  `TauCeti.exists_le_mem_iff_forall_mem_normalizer_traceForm_eq_zero` it satisfies `𝔲 = N(𝔲)^⊥` and
  `N(𝔲) = 𝔲^⊥`.
* The smallest closed subgroup whose Lie algebra contains `𝔲` is connected, and it is solvable,
  because it stabilizes every subspace of `V` stable under `𝔲`. So it lies in a Borel subgroup. Let
  `T` be a maximal torus of this Borel subgroup. A nilpotently acting element of a solvable Lie
  algebra is orthogonal to the whole algebra, so `Lie T` is orthogonal to `𝔲` and normalizes it.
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

/-- Over an algebraically closed field of characteristic zero, a Lie subalgebra acting nilpotently
on a faithful representation is contained in the Lie algebra of a Borel subgroup. -/
private theorem exists_isBorelOverAlgClosed_le_lieSubalgebra
    (hV : Comodule.IsFaithful (k := k) (H := H) (V := V)) {U : LieSubalgebra k 𝔤}
    (hU : ∀ x ∈ U, IsNilpotent (toEnd k 𝔤 V x)) :
    ∃ B : HopfIdeal k H, HopfIdeal.IsBorelOverAlgClosed k H B ∧
      U ≤ B.lieSubalgebra (B := k) := by
  have := hV.finite
  have : IsFaithful k 𝔤 V :=
    (LieModule.isFaithful_compLieHom_moduleEnd_iff _).mpr hV.differential_injective
  let I : HopfIdeal k H := (U : Set 𝔤).algebraicHullHopfIdeal
  have hconn : geometricallyConnectedCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.quotient H I).obj :=
    Set.geometricallyConnected_quotient_algebraicHullHopfIdeal _
  have hUV : LieModule.IsNilpotent U V :=
    (isNilpotent_iff_forall' (R := k)).mpr fun u ↦ hU u u.property
  have hsolv : IsSolvable (I.lieSubalgebra (B := k)) := by
    refine isSolvable_of_forall_lie_mem_of_isNilpotent (V := V) (U := U) fun W hW d hd w hw ↦ ?_
    rw [lie_eq]
    refine (Submodule.mem_lieSubalgebra_stabilizerHopfIdeal_iff W d).mp
      (HopfIdeal.lieSubalgebra_antitone
        (Submodule.stabilizerHopfIdeal_le_algebraicHullHopfIdeal_iff.mpr fun u hu w hw ↦ ?_) hd)
      w hw
    rw [← lie_eq]
    exact hW u hu w hw
  have hI : HopfIdeal.IsBorelCandidate k H I :=
    .mk (smoothCommHopfAlgProperty_of_charZero k _) hconn
      ((geometricallySolvablePointsCommHopfAlgProperty_iff_isSolvable_lieAlgebra hconn).mpr
        ((HopfIdeal.quotientLieEquiv (B := k) I).injective.lieAlgebra_isSolvable))
  obtain ⟨B, hBI, hB⟩ := HopfIdeal.exists_minimal_isBorelCandidate_le H hI
  exact ⟨B, (HopfIdeal.isBorelOverAlgClosed_iff k H B).mpr ⟨inferInstance, hB⟩,
    (Set.subset_lieSubalgebra_algebraicHullHopfIdeal _).trans
      (HopfIdeal.lieSubalgebra_antitone hBI)⟩

/-- A Lie subalgebra acting nilpotently on a faithful representation is orthogonal, for the trace
form, to the Lie algebra of some split maximal torus. -/
private theorem exists_splitMaximalTorus_traceForm_eq_zero
    (hV : Comodule.IsFaithful (k := k) (H := H) (V := V)) {U : LieSubalgebra k 𝔤}
    (hU : ∀ x ∈ U, IsNilpotent (toEnd k 𝔤 V x)) :
    ∃ (r : ℕ) (T : SplitMaximalTorus k H.obj r), ∀ u ∈ U, ∀ y,
      traceForm k 𝔤 V u (BialgHom.cocharacterTangent (X := ULift.{u} (Fin r) →₀ ℤ)
        T.coordinateMap.hom y) = 0 := by
  have := hV.finite
  obtain ⟨B, hB, hUB⟩ := exists_isBorelOverAlgClosed_le_lieSubalgebra hV hU
  obtain ⟨I, hBI, hI⟩ := hB.exists_isMaximalTorus_ge
  obtain ⟨T, hT⟩ := hI.exists_splitMaximalTorus
  refine ⟨_, T, fun u hu y ↦ ?_⟩
  have hcand := ((HopfIdeal.isBorelOverAlgClosed_iff k H B).mp hB).2.prop
  have := (geometricallySolvablePointsCommHopfAlgProperty_iff_isSolvable_lieAlgebra
    hcand.geometricallyConnected).mp hcand.geometricallySolvable
  have : IsSolvable (B.lieSubalgebra (B := k)) :=
    (HopfIdeal.quotientLieEquiv (B := k) B).surjective.lieAlgebra_isSolvable
  have hy : BialgHom.cocharacterTangent (X := ULift.{u} (Fin _) →₀ ℤ) T.coordinateMap.hom y ∈
      B.lieSubalgebra (B := k) := by
    have hle : T.definingIdeal.lieSubalgebra (B := k) ≤ B.lieSubalgebra (B := k) :=
      HopfIdeal.lieSubalgebra_antitone (hBI.trans_eq hT.symm)
    refine hle ?_
    rw [T.lieSubalgebra_definingIdeal, BialgHom.cocharacterTangent_apply,
      BialgHom.cotangentLinearEquiv_tangentVector, LieHom.mem_range]
    exact ⟨_, derivationCompLieHom_apply _ _⟩
  -- `Lie B` acts on `V` by restriction, so its trace form is the restriction of that of `Lie G`.
  have hu' : IsNilpotent (toEnd k (B.lieSubalgebra (B := k)) V ⟨u, hUB hu⟩) := hU u hu
  exact traceForm_eq_zero_of_isSolvable hu' ⟨_, hy⟩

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
    exact BialgHom.iSup_eigenspace_cocharacterTangent _ V y
  have hB : (traceForm k 𝔤 V).Nondegenerate := by
    obtain ⟨r, ⟨T⟩⟩ := SplitMaximalTorus.exists_nonempty_of_isAlgClosed (k := k) (H := H.obj)
    exact (T.isCocharacterLattice_cocharacterTangent hH).nondegenerate_traceForm (hsup T)
  simp only [← lie_eq] at hA ⊢
  obtain ⟨U', hUU', hU', hAU', h₁, h₂⟩ :=
    exists_le_mem_iff_forall_mem_normalizer_traceForm_eq_zero hB hA (by rwa [toEnd_eq]) hAU
  obtain ⟨r, T, hT⟩ := exists_splitMaximalTorus_traceForm_eq_zero hV hU'
  obtain ⟨y, hy, hg⟩ :=
    (T.isCocharacterLattice_cocharacterTangent hH).exists_le_iSup_eigenspace_forall_mem (hsup T)
      (fun y ↦ (h₂ _).mpr fun u hu ↦ by rw [traceForm_comm]; exact hT u hu y) h₁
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

variable (H) in
omit [IsAlgClosed k] [CharZero k] in
/-- The Lie algebra of the identity component is that of the group. -/
private noncomputable def identityComponentLieEquiv :
    Derivation k (FiniteTypeCommHopfAlgCat.identityComponent H) (Bialgebra.CounitAlgebra k
      (FiniteTypeCommHopfAlgCat.identityComponent H) k) ≃ₗ⁅k⁆ 𝔤 :=
  LieEquiv.ofBijective (derivationCompLieHom (B := k)
      (CommHopfAlgCat.mkQuotient H.obj HopfAlgebra.identityComponentHopfIdeal).hom) <| by
    rw [HopfIdeal.derivationCompLieHom_mkQuotient]
    refine ⟨HopfIdeal.quotientLieHom_injective _, LieHom.range_eq_top _ |>.mp ?_⟩
    rw [← HopfIdeal.lieSubalgebra_eq_range]
    exact HopfIdeal.lieSubalgebra_identityComponentHopfIdeal_eq_top

omit [IsAlgClosed k] [CharZero k] in
/-- The adjoint action of a rational point normalizing a closed subgroup preserves the Lie algebra
of this subgroup. -/
private theorem adDerivationLieEquiv_mem_lieSubalgebra {I : HopfIdeal k H}
    {g : WithConv (H →ₐ[k] k)} (hg : I.conjugate g = I) {x : 𝔤}
    (hx : x ∈ I.lieSubalgebra (B := k)) :
    Derivation.adDerivationLieEquiv k ((Bialgebra.CounitAlgebra.pointsMulEquiv k H k).symm g) x ∈
      I.lieSubalgebra (B := k) := by
  simpa only [Algebra.ofId_self, AlgHom.mapValue_id, MonoidHom.id_apply,
    ← Derivation.adDerivationLieEquiv_pointInCounitAlgebra,
    Derivation.pointInCounitAlgebra_eq_pointsMulEquiv_symm] using
    HopfIdeal.adjointRepresentation_apply_mem_lieSubalgebra hg.ge hx

omit [IsAlgClosed k] [CharZero k] in
/-- The action of a rational point of `G` on `V`, as a linear automorphism. -/
private noncomputable def pointLinearEquiv (g : WithConv (H →ₐ[k] k)) : V ≃ₗ[k] V :=
  LinearMap.GeneralLinearGroup.toLinearEquiv
    (Representation.asGroupHom (Comodule.basePointsRepresentation (H := H) V) g)

omit [IsAlgClosed k] [CharZero k] in
private theorem pointLinearEquiv_apply (g : WithConv (H →ₐ[k] k)) (v : V) :
    pointLinearEquiv g v = Comodule.basePointsRepresentation (H := H) V g v :=
  LinearMap.congr_fun (Representation.asGroupHom_apply
    (Comodule.basePointsRepresentation (H := H) V) g) v

/-- **The Borel–Tits theorem in characteristic zero.** Let `G` be an affine group of finite type
over an algebraically closed field of characteristic zero, with reductive identity component. For
every unipotent closed subgroup `U` of `G`, cut out by the Hopf ideal `I`, there is a cocharacter
`λ` of `G` such that `U` is contained in `U(λ)` and the normalizer of `U` in `G(k)` is contained in
`P(λ)(k)`. -/
theorem exists_unipotentDefiningHopfIdeal_le_forall_mem_parabolic
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.identityComponent H))
    {I : HopfIdeal k H}
    (hunip : smoothUnipotentCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient H I)) :
    ∃ l : H →ₐc[k] LaurentPolynomial k, l.unipotentDefiningHopfIdeal ≤ I ∧
      ∀ g : WithConv (H →ₐ[k] k), I.conjugate g = I → g ∈ Cocharacter.parabolic k l := by
  obtain ⟨V, hV⟩ := Comodule.exists_isFaithful (k := k) (H := H)
  have := hV.finite
  let E := FiniteTypeCommHopfAlgCat.identityComponent H
  let q : H →ₐc[k] E :=
    (CommHopfAlgCat.mkQuotient H.obj HopfAlgebra.identityComponentHopfIdeal).hom
  have hq : Function.Surjective q := CommHopfAlgCat.mkQuotient_surjective _ _
  let e := identityComponentLieEquiv H
  have he (x) : e x = derivationComp (B := k) q x := derivationCompLieHom_apply _ _
  let _ : Comodule k E V := Comodule.Corestrict q.toCoalgHom
  have hVE : Comodule.IsFaithful (k := k) (H := E) (V := V) :=
    Comodule.isFaithful_corestrict_of_surjective q hq hV
  have hdiff (x) : Comodule.differential (R := k) (H := E) (M := V) x =
      Comodule.differential (R := k) (H := H) (M := V) (e x) :=
    LinearMap.ext fun v ↦ (Comodule.differential_corestrict V q x v).trans (by rw [he])
  let Ad (g : WithConv (H →ₐ[k] k)) := Derivation.adDerivationLieEquiv k
    ((Bialgebra.CounitAlgebra.pointsMulEquiv k H k).symm g)
  let ρ (g : WithConv (H →ₐ[k] k)) : V ≃ₗ[k] V := pointLinearEquiv g
  have hρ (g) (v : V) : ρ g v = _ := pointLinearEquiv_apply g v
  have hAd (g x) (v : V) : Comodule.differential (R := k) (H := E) (M := V)
      (((e.trans (Ad g)).trans e.symm) x) (ρ g v) =
        ρ g (Comodule.differential (R := k) (H := E) (M := V) x v) := by
    rw [hdiff, hdiff, hρ, hρ, LieEquiv.trans_apply, LieEquiv.trans_apply, LieEquiv.apply_symm_apply,
      Derivation.adDerivationLieEquiv_apply]
    exact (LinearMap.congr_fun (Comodule.basePointsRepresentation_mul_differential g (e x)) v).symm
  let U := (I.lieSubalgebra (B := k)).comap e.toLieHom
  have hU (x) : x ∈ U ↔ e x ∈ I.lieSubalgebra (B := k) := by
    rw [LieSubalgebra.mem_comap, LieEquiv.coe_toLieHom]
  obtain ⟨l, hl, hlg⟩ := exists_cocharacter_le_lieSubalgebra_unipotentDefiningHopfIdeal hH hVE
    (A := {φ | ∃ g, I.conjugate g = I ∧ φ = (e.trans (Ad g)).trans e.symm}) (U := U)
    (by rintro _ ⟨g, -, rfl⟩; exact ⟨ρ g, hAd g⟩)
    (fun x hx ↦ by
      rw [hdiff]
      exact HopfIdeal.isNilpotent_differential_of_mem_lieSubalgebra
        ((smoothUnipotentCommHopfAlgProperty.iff_smooth_and_forall_isUnipotentPoint k).mp hunip).2
        V ((hU x).mp hx))
    (by
      rintro _ ⟨g, hg, rfl⟩ x hx
      rw [hU, LieEquiv.trans_apply, LieEquiv.trans_apply, LieEquiv.apply_symm_apply]
      exact adDerivationLieEquiv_mem_lieSubalgebra hg ((hU x).mp hx))
  refine ⟨l.comp q, HopfIdeal.le_of_lieSubalgebra_le_of_geometricallyConnected
    hunip.geometricallyConnected fun x hx ↦ ?_, fun g hg ↦ ?_⟩
  · have hx' := hl ((hU (e.symm x)).mpr (by rwa [e.apply_symm_apply]))
    rw [← e.apply_symm_apply x, he]
    refine (BialgHom.derivationComp_mem_lieSubalgebra_unipotentDefiningHopfIdeal_iff
      (fun a b hab ↦ e.injective ?_) l).mpr hx'
    rw [LieEquiv.coe_toLieHom, he, he, hab]
  · refine (hV.mem_parabolic_iff_mapsTo_basePointsRepresentation_weightFiltration _).mpr
      fun n v hv ↦ ?_
    rw [SetLike.mem_coe, ← hρ, ← BialgHom.weightFiltration_corestrict] at *
    exact hlg _ ⟨g, hg, rfl⟩ (ρ g) (hAd g) n v hv

end TauCeti
