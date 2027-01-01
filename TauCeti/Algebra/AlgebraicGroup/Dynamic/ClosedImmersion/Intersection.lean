/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Diagonalizable
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.IdentityComponent
import TauCeti.Algebra.AlgebraicGroup.Dynamic.ClosedImmersion.Ideals
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Smooth
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Intersection

/-!
# Smooth connected intersections with dynamic parabolics and Levis

Let `Z` be a smooth connected closed subgroup of an affine group `G` over a field.
If a cocharacter `λ` factors through `Z`, the scheme-theoretic intersections
`Z ∩ P_G(λ)` and `Z ∩ Z_G(λ)` are smooth and geometrically connected. Indeed they are
the dynamic parabolic and Levi of the restricted cocharacter in `Z`, so the big cell
theorem applies inside `Z`. The ambient group need not be smooth. Smoothness of the intersections
alone holds over any commutative ring, without connectedness of `Z`.

For two commuting cocharacters of a smooth connected group this gives connectedness
of the intersection of their parabolics, of either Levi with the other parabolic,
and of the common Levi factor in the four-factor decomposition of Dudas–Michel,
*Lectures on finite reductive groups and their representations*, Proposition 8.9.

Over a field, a smooth closed subgroup containing the cocharacter contains the identity component
of the Levi exactly when its Lie algebra contains that of the Levi
(`BialgHom.le_identityComponent_leviDefiningHopfIdeal_iff`), since its intersection with the Levi is
smooth.

For cocharacters `ψ`, `ψ'` and `ψ''` of a diagonalizable subgroup `D(X)` of a smooth connected
group, `P(ψ'') = P(ψ) ∩ P(ψ')` as soon as the nontrivial adjoint weights pairing nonnegatively with
`ψ''` are those pairing nonnegatively with both `ψ` and `ψ'`
(`BialgHom.parabolicDefiningHopfIdeal_cocharacter_eq_sup`): the intersection is smooth and
connected, and its Lie algebra is contained in that of `P(ψ'')` (its adjoint weights pair
nonnegatively with `ψ''`), so it lies in `P(ψ'')`.
-/

public section

open TauCeti TauCeti.Cocharacter

namespace BialgHom

universe u v

section

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{v} R}
  {I : HopfIdeal R H} {l : H →ₐc[R] LaurentPolynomial R}

/-- A smooth closed subgroup containing the cocharacter meets the ambient dynamic parabolic
in a smooth subgroup over any commutative ring. -/
theorem smoothCommHopfAlgProperty_quotient_sup_parabolicDefiningHopfIdeal
    (hI : I.toIdeal ≤ RingHom.ker l.toAlgHom.toRingHom) [Algebra.Smooth R (H ⧸ I.toIdeal)] :
    smoothCommHopfAlgProperty R
      (CommHopfAlgCat.quotient H (I ⊔ parabolicDefiningHopfIdeal l)) := by
  rw [(smoothCommHopfAlgProperty R).prop_quotient_sup_iff,
    ← parabolicDefiningHopfIdeal_liftBialgHom hI]
  exact (smoothCommHopfAlgProperty_iff _).mpr inferInstance

/-- A smooth closed subgroup containing the cocharacter meets the ambient dynamic Levi
in a smooth subgroup over any commutative ring. -/
theorem smoothCommHopfAlgProperty_quotient_sup_leviDefiningHopfIdeal
    (hI : I.toIdeal ≤ RingHom.ker l.toAlgHom.toRingHom) [Algebra.Smooth R (H ⧸ I.toIdeal)] :
    smoothCommHopfAlgProperty R
      (CommHopfAlgCat.quotient H (I ⊔ leviDefiningHopfIdeal l)) := by
  rw [(smoothCommHopfAlgProperty R).prop_quotient_sup_iff,
    ← leviDefiningHopfIdeal_liftBialgHom hI]
  exact (smoothCommHopfAlgProperty_iff _).mpr inferInstance

end

variable {k : Type u} [Field k] {H : CommHopfAlgCat.{u} k}
  {I : HopfIdeal k H} {l : H →ₐc[k] LaurentPolynomial k}

/-- **The Lie algebra decides whether a smooth closed subgroup contains the identity component of a
dynamic Levi.** Let `I` cut out a smooth closed subgroup through which the cocharacter `l` factors.
It contains the identity component of the Levi `Z(l)` exactly when its Lie algebra contains that of
`Z(l)`. In the order on Hopf ideals, `I ≤ J` says that the subgroup cut out by `I` contains the one
cut out by `J`. -/
theorem le_identityComponent_leviDefiningHopfIdeal_iff [Algebra.FiniteType k H]
    (hI : I.toIdeal ≤ RingHom.ker l.toAlgHom.toRingHom) [Algebra.Smooth k (H ⧸ I.toIdeal)] :
    I ≤ HopfIdeal.identityComponent (H := FiniteTypeCommHopfAlgCat.of k H)
        (leviDefiningHopfIdeal l) ↔
      (leviDefiningHopfIdeal l).lieSubalgebra (B := k) ≤ I.lieSubalgebra (B := k) := by
  have : Algebra.Smooth k (H ⧸ (leviDefiningHopfIdeal l ⊔ I).toIdeal) := by
    rw [sup_comm]
    exact (smoothCommHopfAlgProperty_iff _).mp
      (smoothCommHopfAlgProperty_quotient_sup_leviDefiningHopfIdeal hI)
  exact ⟨fun h ↦ (HopfIdeal.lieSubalgebra_identityComponent (H := FiniteTypeCommHopfAlgCat.of k H)
      _).ge.trans (HopfIdeal.lieSubalgebra_antitone h),
    HopfIdeal.le_identityComponent_of_lieSubalgebra_le (H := FiniteTypeCommHopfAlgCat.of k H)⟩

/-- For a smooth connected closed subgroup containing the cocharacter,
its intersection with the dynamic parabolic is smooth and geometrically connected. -/
theorem smooth_geometricallyConnected_quotient_sup_parabolicDefiningHopfIdeal
    (hI : I.toIdeal ≤ RingHom.ker l.toAlgHom.toRingHom)
    [Algebra.Smooth k (H ⧸ I.toIdeal)] [ConnectedSpace (PrimeSpectrum (H ⧸ I.toIdeal))] :
    (smoothCommHopfAlgProperty k ⊓ geometricallyConnectedCommHopfAlgProperty k)
      (CommHopfAlgCat.quotient H (I ⊔ parabolicDefiningHopfIdeal l)) := by
  refine ⟨smoothCommHopfAlgProperty_quotient_sup_parabolicDefiningHopfIdeal hI, ?_⟩
  rw [(geometricallyConnectedCommHopfAlgProperty k).prop_quotient_sup_iff,
    ← parabolicDefiningHopfIdeal_liftBialgHom hI]
  exact geometricallyConnectedCommHopfAlgProperty_quotient_parabolicDefiningHopfIdeal _

/-- For a smooth connected closed subgroup containing the cocharacter,
its intersection with the dynamic Levi is smooth and geometrically connected. -/
theorem smooth_geometricallyConnected_quotient_sup_leviDefiningHopfIdeal
    (hI : I.toIdeal ≤ RingHom.ker l.toAlgHom.toRingHom)
    [Algebra.Smooth k (H ⧸ I.toIdeal)] [ConnectedSpace (PrimeSpectrum (H ⧸ I.toIdeal))] :
    (smoothCommHopfAlgProperty k ⊓ geometricallyConnectedCommHopfAlgProperty k)
      (CommHopfAlgCat.quotient H (I ⊔ leviDefiningHopfIdeal l)) := by
  refine ⟨smoothCommHopfAlgProperty_quotient_sup_leviDefiningHopfIdeal hI, ?_⟩
  rw [(geometricallyConnectedCommHopfAlgProperty k).prop_quotient_sup_iff,
    ← leviDefiningHopfIdeal_liftBialgHom hI]
  exact geometricallyConnectedCommHopfAlgProperty_quotient_leviDefiningHopfIdeal _

variable [Algebra.Smooth k H] [ConnectedSpace (PrimeSpectrum H)]
  {m : H →ₐc[k] LaurentPolynomial k}

/-- The intersection of two dynamic parabolics is smooth and geometrically connected
if the second cocharacter factors through the first parabolic. In particular the
cocharacters need not commute. -/
theorem smooth_geometricallyConnected_quotient_parabolicDefiningHopfIdeal_sup
    (h : (parabolicDefiningHopfIdeal l).toIdeal ≤ RingHom.ker m.toAlgHom.toRingHom) :
    (smoothCommHopfAlgProperty k ⊓ geometricallyConnectedCommHopfAlgProperty k)
      (CommHopfAlgCat.quotient H
        (parabolicDefiningHopfIdeal l ⊔ parabolicDefiningHopfIdeal m)) := by
  have := geometricallyConnectedCommHopfAlgProperty.connectedSpace
    l.geometricallyConnectedCommHopfAlgProperty_quotient_parabolicDefiningHopfIdeal
  exact smooth_geometricallyConnected_quotient_sup_parabolicDefiningHopfIdeal h

/-- The intersection of a dynamic parabolic with the Levi of any cocharacter
of that parabolic is smooth and geometrically connected. -/
theorem smooth_geometricallyConnected_quotient_parabolicDefiningHopfIdeal_sup_levi
    (h : (parabolicDefiningHopfIdeal l).toIdeal ≤ RingHom.ker m.toAlgHom.toRingHom) :
    (smoothCommHopfAlgProperty k ⊓ geometricallyConnectedCommHopfAlgProperty k)
      (CommHopfAlgCat.quotient H (parabolicDefiningHopfIdeal l ⊔ leviDefiningHopfIdeal m)) := by
  have := geometricallyConnectedCommHopfAlgProperty.connectedSpace
    l.geometricallyConnectedCommHopfAlgProperty_quotient_parabolicDefiningHopfIdeal
  exact smooth_geometricallyConnected_quotient_sup_leviDefiningHopfIdeal h

/-- The common Levi factor for two commuting cocharacters is smooth and
geometrically connected. -/
theorem smooth_geometricallyConnected_quotient_leviDefiningHopfIdeal_sup
    (h : (leviDefiningHopfIdeal l).toIdeal ≤ RingHom.ker m.toAlgHom.toRingHom) :
    (smoothCommHopfAlgProperty k ⊓ geometricallyConnectedCommHopfAlgProperty k)
      (CommHopfAlgCat.quotient H (leviDefiningHopfIdeal l ⊔ leviDefiningHopfIdeal m)) := by
  have := geometricallyConnectedCommHopfAlgProperty.connectedSpace
    l.geometricallyConnectedCommHopfAlgProperty_quotient_leviDefiningHopfIdeal
  exact smooth_geometricallyConnected_quotient_sup_leviDefiningHopfIdeal h

/-- **Intersections of dynamic parabolic subgroups of cocharacters of a diagonalizable subgroup.**
Let `ψ`, `ψ'` and `ψ''` be cocharacters of a diagonalizable group `D(X)` with a homomorphism
`D(X) → G`, for a smooth connected affine group `G` of finite type over a field. If a nontrivial
adjoint weight pairs nonnegatively with `ψ''` exactly when it pairs nonnegatively with `ψ` and with
`ψ'`, then the dynamic parabolic subgroup of `ψ''` is the intersection of those of `ψ` and `ψ'`.
Hopf ideals reverse inclusions of closed subgroups, so the intersection is the join of the
ideals. -/
theorem parabolicDefiningHopfIdeal_cocharacter_eq_sup [Algebra.FiniteType k H] {X : Type u}
    [CommGroup X] (π : H →ₐc[k] MonoidAlgebra k X) {ψ ψ' ψ'' : X →* Multiplicative ℤ}
    (h : ∀ χ ∈ Derivation.nontrivialAdjointWeights π, 0 ≤ DiagonalizableGroup.pairing χ ψ'' ↔
      0 ≤ DiagonalizableGroup.pairing χ ψ ∧ 0 ≤ DiagonalizableGroup.pairing χ ψ') :
    parabolicDefiningHopfIdeal (π.cocharacter ψ'') =
      parabolicDefiningHopfIdeal (π.cocharacter ψ) ⊔
        parabolicDefiningHopfIdeal (π.cocharacter ψ') := by
  have hle (ψ₀ : X →* Multiplicative ℤ) (h₀ : ∀ χ ∈ Derivation.nontrivialAdjointWeights π,
      0 ≤ DiagonalizableGroup.pairing χ ψ'' → 0 ≤ DiagonalizableGroup.pairing χ ψ₀) :=
    (parabolicDefiningHopfIdeal_cocharacter_le_iff (H := FiniteTypeCommHopfAlgCat.of k H)
      π ψ'' ψ₀).mpr h₀
  refine le_antisymm ?_ (sup_le (hle ψ fun χ hχ hχ'' ↦ ((h χ hχ).mp hχ'').1)
    (hle ψ' fun χ hχ hχ'' ↦ ((h χ hχ).mp hχ'').2))
  -- The intersection is smooth and connected, and its weights pair nonnegatively with `ψ''`.
  set I := parabolicDefiningHopfIdeal (π.cocharacter ψ) ⊔
    parabolicDefiningHopfIdeal (π.cocharacter ψ')
  have hker := π.parabolicDefiningHopfIdeal_cocharacter_le_ker ψ
  have hIπ : I.toIdeal ≤ RingHom.ker π.toAlgHom.toRingHom := by
    rw [HopfIdeal.sup_toIdeal]
    exact sup_le hker (π.parabolicDefiningHopfIdeal_cocharacter_le_ker ψ')
  have hI := smooth_geometricallyConnected_quotient_parabolicDefiningHopfIdeal_sup
    (m := π.cocharacter ψ') (hker.trans (π.ker_le_ker_cocharacter ψ'))
  have : Algebra.Smooth k (H ⧸ I.toIdeal) := (smoothCommHopfAlgProperty_iff _).mp hI.1
  have hle'' := parabolicDefiningHopfIdeal_cocharacter_comp_mkBialgHom_le_iff
    (H := FiniteTypeCommHopfAlgCat.of k H) I hI.2 (Bialgebra.Quotient.liftBialgHom I.toIdeal π hIπ)
    ψ''
  rw [Bialgebra.Quotient.liftBialgHom_comp_mkBialgHom] at hle''
  refine hle''.mpr fun χ hχ ↦ (h χ ?_).mpr
    ⟨π.pairing_nonneg_of_mem_nontrivialAdjointWeights_liftBialgHom le_sup_left hIπ hχ,
      π.pairing_nonneg_of_mem_nontrivialAdjointWeights_liftBialgHom le_sup_right hIπ hχ⟩
  -- The differential of the closed immersion is injective, so weights of the intersection are
  -- weights of `G`.
  let φ := Bialgebra.Quotient.mkBialgHom (R := k) I.toIdeal
  have hinj := φ.dualCotangentMap_injective_of_surjective
    (Bialgebra.Quotient.mkBialgHom_surjective I.toIdeal)
  simpa [φ] using φ.nontrivialAdjointWeights_subset_comp_of_injOn _ (fun _ _ ↦ hinj.injOn) hχ

end BialgHom
