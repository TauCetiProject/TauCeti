/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.SlopeProtorus.Newton.Basic
public import TauCeti.Algebra.AlgebraicGroup.WeaklyAdmissible.Basic
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight.Basis
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Central
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Dynamic.WeightFiltration.Tower
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.SlopeSpace.Basic
import TauCeti.LinearAlgebra.Submodule.EqOn
import TauCeti.LinearAlgebra.TensorProduct.Tower
import TauCeti.RingTheory.Isocrystal.WeaklyAdmissible.Existence
import TauCeti.RingTheory.Isocrystal.WeaklyAdmissible.WeightBasis

/-!
# Weakly admissible pairs with a central cocharacter

Let `G = Spec H` be an affine group over a field `E`, let `L / E` be a field extension with an
endomorphism `σ` over `E` which preserves a valuation `v` with values in `ℤᵐ⁰`, and let `K / L` be a
field extension. Let `b ∈ G(L)` be a point with a Newton morphism `ν_b : D → G_L`, where `D` is the
slope protorus, and let `l` be a cocharacter of `G` over `E`. Through the character `D → 𝔾ₘ` of
slope `1` it is a homomorphism `D → G`.

If `ν_b` is this homomorphism, the pair of `b` and `l` is weakly admissible. Conversely, if `l` is
central and the pair is weakly admissible, then `ν_b` is this homomorphism. The conjugates of a
central `l` are all equal to `l`, so its flag variety is a point, and the criterion decides whether
the weakly admissible locus is empty. For the trivial cocharacter it says that `(b, l)` is weakly
admissible if and only if `ν_b` is trivial.

For the first statement, the filtration by the weights of `l` and the slopes of `b` have a common
basis of vectors whose weights are their slopes, so every stable subspace has the same Hodge and
Newton number. For the converse, let `l` have only the weight `n` on a representation. The Newton
slopes are majorized by the constant tuple `n`, so all of them are `n`. As `l` is central, its
weight spaces in every representation are subrepresentations, to which this applies. The group `G`
need not be reductive or of finite type.

## Main results

* `TauCeti.IsWeaklyAdmissiblePair.slopeSpace_eq_top`: if `l` has only the weight `n` on a
  representation, then `n` is the only slope of `b`.
* `TauCeti.isWeaklyAdmissiblePair_of_newtonHom_eq`: the pair of `b` and its Newton morphism.
* `TauCeti.isWeaklyAdmissiblePair_iff_newtonHom_eq`: the criterion for a central cocharacter.
* `TauCeti.isWeaklyAdmissiblePair_trivialCocharacter_iff`: the criterion for the trivial
  cocharacter.

## References

* M. Rapoport and Th. Zink, *Period spaces for p-divisible groups*, Annals of Mathematics Studies
  141, Princeton University Press (1996), Chapter 1.
* M. Rapoport and E. Viehmann, *Towards a theory of local Shimura varieties*, Münster J. Math. 7
  (2014), Proposition 3.1.
-/

public section

open Module Multiplicative TauCeti WithConv
open scoped TensorProduct WithZero

attribute [local instance] Comodule.baseChange

namespace TauCeti

variable {E L K H : Type*} [Field E] [Field L] [Algebra E L] [Field K]
  [Algebra E K] [Algebra L K] [IsScalarTower E L K] [CommRing H] [HopfAlgebra E H]
  {v : Valuation L ℤᵐ⁰} {σ : L →ₐ[E] L} {b : WithConv (H →ₐ[E] L)} {ϖ : L}
  {l : H →ₐc[E] LaurentPolynomial E}

/-- **One weight forces one slope.** Let a conjugate of the cocharacter `l` form a weakly admissible
pair with `b`, and let `V` be a representation on which `l` has only the weight `n`. Then `n` is the
only slope of `b ∘ (σ ⊗ id)` on `L ⊗[E] V`. The slope spaces of the regular representation are
assumed to span, so that `b` has slopes. The representation may be infinite-dimensional. -/
theorem IsWeaklyAdmissiblePair.slopeSpace_eq_top {g : WithConv (K ⊗[E] H →ₐ[K] K)}
    (hadm : IsWeaklyAdmissiblePair v σ b ((l.baseChangeCocharacter K).conjCocharacter g))
    (hv : ∀ x, v (σ x) = v x) (hvϖ : v ϖ = WithZero.exp (-1)) (hσϖ : σ ϖ = ϖ)
    (h : ⨆ q, (Comodule.semilinearEndOfPoint H σ b).slopeSpace ϖ q = ⊤)
    {V : Type*} [AddCommGroup V] [Module E V] [Comodule E H V] {n : ℤ}
    (hn : l.cocharacterWeightSpace V n = ⊤) :
    (Comodule.semilinearEndOfPoint V σ b).slopeSpace ϖ n = ⊤ := by
  -- Every vector of `V` lies in a finite-dimensional subrepresentation.
  wlog hV : FiniteDimensional E V generalizing V
  · refine eq_top_iff.2 fun y _ ↦ ?_
    induction y using TensorProduct.inductionOn with
    | add y z hy hz => exact add_mem (hy trivial) (hz trivial)
    | tmul c x =>
      obtain ⟨N, hN, hxN⟩ := Subcomodule.exists_finite_subcomodule_mem (R := E) (C := H) x
      have hNn : l.cocharacterWeightSpace N n = ⊤ := by
        rw [BialgHom.cocharacterWeightSpace_def] at hn ⊢
        rw [DiagonalizableGroup.weightSpace_subcomodule, hn, Submodule.comap_top]
      have hx : (c ⊗ₜ ⟨x, hxN⟩ : L ⊗[E] N) ∈
          (Comodule.semilinearEndOfPoint N σ b).slopeSpace ϖ n := this hNn hN ▸ Submodule.mem_top
      simpa using LinearMap.map_mem_slopeSpace _
        (Comodule.baseChange_semilinearEndOfPoint σ (Subcomodule.subtype N) b) hx
  obtain ⟨s, hs⟩ := LinearMap.exists_hasNewtonSlopes_of_iSup_slopeSpace_eq_top
    (Φ := Comodule.semilinearEndOfPoint V σ b) hσϖ <|
      Comodule.iSup_slopeSpace_semilinearEndOfPoint_eq_top_of_regular hσϖ h
  have hF := BialgHom.hasFiltrationType_towerWeightFiltration_conjCocharacter (L := L) l g
    ((finBasis E V).reindex (finCongr (finrank_baseChange (R := L)).symm))
    (w := fun _ ↦ n) fun i ↦ hn ▸ Submodule.mem_top
  have hmaj := (hadm.isWeaklyAdmissible hv V).majorizes hv hvϖ hs hF
  rw [majorizes_const_iff] at hmaj
  exact (hs.slopeSpace_eq_top_iff (σ := (σ : L →+* L)) hv (v.ne_zero_iff.1 (by simp [hvϖ]))
    (by simp [hvϖ, ← WithZero.exp_zero])).2 (congrFun hmaj)

/-- The vectors of weight `n` for `l`, regarded as a homomorphism `D → G_L`, are the vectors of
weight `n` for `l`. -/
private theorem weightSpace_character_one_comp (V : Type*) [AddCommGroup V] [Module E V]
    [Comodule E H V] (n : ℤ) :
    DiagonalizableGroup.weightSpace (L ⊗[E] V)
      (((SlopeProtorus.character E 1).comp l).monoidAlgebraBaseChange L).toCoalgHom
        (ofAdd (n : ℚ)) = (l.cocharacterWeightSpace V n).baseChange L := by
  rw [DiagonalizableGroup.weightSpace_monoidAlgebraBaseChange, ← mul_one (n : ℚ),
    SlopeProtorus.weightSpace_character_comp _ _ one_ne_zero]

variable (hv : ∀ x, v (σ x) = v x) (hvϖ : v ϖ = WithZero.exp (-1)) (hϖ : ϖ ≠ 0) (hσϖ : σ ϖ = ϖ)
  (h : DirectSum.IsInternal ((Comodule.semilinearEndOfPoint H σ b).slopeSpace ϖ))
include hv hvϖ

/-- **The Newton morphism of a pair with a central cocharacter.** If `l` is central and the pair of
`b` and `l` is weakly admissible, then the Newton morphism of `b` is `l`, regarded as a homomorphism
from the slope protorus through the character of slope `1`. -/
theorem IsWeaklyAdmissiblePair.newtonHom_eq
    (hadm : IsWeaklyAdmissiblePair v σ b (l.baseChangeCocharacter K))
    (hl : HopfAlgebra.IsCentralPoint (toConv l.toAlgHom)) :
    SlopeProtorus.newtonHom hϖ hσϖ h =
      ((SlopeProtorus.character E 1).comp l).monoidAlgebraBaseChange L := by
  let π := (AddMonoidAlgebra.toMultiplicativeBialgEquiv E E ℤ).toBialgHom.comp l
  have hπ : BialgHom.centralizerHopfIdeal π = ⊥ :=
    (BialgHom.centralizerHopfIdeal_eq_bot_iff_isCentralPoint π).2 <| by
      simpa only [π, AlgHom.mapValue_apply, ofConv_toConv, BialgHom.comp_toAlgHom] using
        hl.mapValue (AddMonoidAlgebra.toMultiplicativeBialgEquiv E E ℤ).toBialgHom.toAlgHom
  rw [← BialgHom.conjCocharacter_one (l.baseChangeCocharacter K)] at hadm
  -- Both sides are determined by the weights of the functions `1 ⊗ x`.
  refine BialgHom.coe_toAlgHom_injective (Algebra.TensorProduct.ext (Subsingleton.elim _ _) ?_)
  refine Submodule.hom_ext_of_iSup_eq_top (l.iSup_cocharacterWeightSpace_eq_top H) fun n x hx ↦ ?_
  have hν : (1 ⊗ₜ x : L ⊗[E] H) ∈ DiagonalizableGroup.weightSpace (L ⊗[E] H)
      (((SlopeProtorus.character E 1).comp l).monoidAlgebraBaseChange L).toCoalgHom
        (ofAdd (n : ℚ)) := by
    rw [weightSpace_character_one_comp]
    exact Submodule.tmul_mem_baseChange_of_mem _ hx
  have hN : (1 ⊗ₜ x : L ⊗[E] H) ∈ DiagonalizableGroup.weightSpace (L ⊗[E] H)
      (SlopeProtorus.newtonHom hϖ hσϖ h).toCoalgHom (ofAdd (n : ℚ)) := by
    -- The functions of weight `n` are a subrepresentation, on which `l` has only the weight `n`.
    rw [BialgHom.cocharacterWeightSpace_def] at hx
    let N := DiagonalizableGroup.weightSubcomodule H π.toCoalgHom
      (BialgHom.map_comul_eq_comm_map_comul_of_centralizerHopfIdeal_eq_bot π hπ) (ofAdd n)
    have hNn : l.cocharacterWeightSpace N n = ⊤ := by
      rw [BialgHom.cocharacterWeightSpace_def, DiagonalizableGroup.weightSpace_subcomodule]
      exact Submodule.eq_top_iff'.2 fun y ↦ Submodule.mem_comap.2
        (DiagonalizableGroup.mem_weightSubcomodule.1 y.property)
    have hxs : (1 ⊗ₜ ⟨x, DiagonalizableGroup.mem_weightSubcomodule.2 hx⟩ : L ⊗[E] N) ∈
        (Comodule.semilinearEndOfPoint N σ b).slopeSpace ϖ n :=
      hadm.slopeSpace_eq_top hv hvϖ hσϖ h.submodule_iSup_eq_top hNn ▸ Submodule.mem_top
    refine SlopeProtorus.slopeSpace_le_weightSpace_newtonHom H hϖ hσϖ h n ?_
    simpa using LinearMap.map_mem_slopeSpace _
      (Comodule.baseChange_semilinearEndOfPoint σ (Subcomodule.subtype N) b) hxs
  rw [Comodule.baseChange_self] at hν hN
  have key := (DiagonalizableGroup.map_eq_counit_smul_single_of_mem_weightSpace _ hN).trans
    (DiagonalizableGroup.map_eq_counit_smul_single_of_mem_weightSpace _ hν).symm
  simpa using key

/-- **The pair of a point and its Newton morphism.** If the Newton morphism of `b` is a cocharacter
`l` of `G` over `E`, regarded as a homomorphism from the slope protorus through the character of
slope `1`, then the pair of `b` and `l` is weakly admissible. -/
theorem isWeaklyAdmissiblePair_of_newtonHom_eq
    (hl : SlopeProtorus.newtonHom hϖ hσϖ h =
      ((SlopeProtorus.character E 1).comp l).monoidAlgebraBaseChange L) :
    IsWeaklyAdmissiblePair v σ b (l.baseChangeCocharacter K) :=
  isWeaklyAdmissiblePair_iff.2 fun n _ ↦ by
  obtain ⟨ι, _, f, w, hf⟩ := l.exists_basis_mem_cocharacterWeightSpace (Fin n → E)
  have hweight (m : ℤ) : (Comodule.semilinearEndOfPoint (Fin n → E) σ b).slopeSpace ϖ m =
      (l.cocharacterWeightSpace (Fin n → E) m).baseChange L := by
    rw [← SlopeProtorus.weightSpace_newtonHom _ hϖ hσϖ h, hl, weightSpace_character_one_comp]
  -- The weights of `l` are the Newton slopes. Choose a corresponding decent basis `e`.
  have hs : (Comodule.semilinearEndOfPoint (Fin n → E) σ b).HasNewtonSlopes ϖ fun i ↦ (w i : ℚ) :=
    SlopeProtorus.hasNewtonSlopes_of_forall_mem_weightSpace_newtonHom hϖ hσϖ h
      (f.baseChange L) fun i ↦ by
        rw [SlopeProtorus.weightSpace_newtonHom, hweight, Basis.baseChange_apply]
        exact Submodule.tmul_mem_baseChange_of_mem _ (hf i)
  obtain ⟨e, r, a, hr, ha, he⟩ := LinearMap.hasNewtonSlopes_iff.1 hs
  -- The vectors of `e` are weight vectors for `l`, so they span the filtration.
  have hew (i : ι) : (IsScalarTower.toAlgHom E L K).toLinearMap.rTensor (Fin n → E) (e i) ∈
      (l.baseChangeCocharacter K).cocharacterWeightSpace (K ⊗[E] (Fin n → E)) (w i) := by
    have hei := LinearMap.mem_slopeSpace_of_iterate_eq hr (ha i) (he i)
    rw [hweight] at hei
    have hmem := Submodule.mem_map_of_mem (f := (TensorProduct.AlgebraTensorModule.cancelBaseChange
      E L K K (Fin n → E)).toLinearMap) (Submodule.tmul_mem_baseChange_of_mem (1 : K) hei)
    rwa [Submodule.map_cancelBaseChange_baseChange_baseChange, LinearEquiv.coe_toLinearMap,
      TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul_eq_smul_rTensor, one_smul,
      ← BialgHom.cocharacterWeightSpace_baseChange] at hmem
  refine LinearMap.isWeaklyAdmissible_of_forall_eq_span (σ := (σ : L →+* L)) hv hr
    (fun i ↦ zpow_ne_zero (a i) hϖ) he one_pos (w := fun _ ↦ w) (fun i ↦ ?_) fun m hm i ↦ ?_
  · simp [hvϖ, ha, hr.ne']
  · obtain rfl : m = 0 := by omega
    simpa using BialgHom.towerWeightFiltration_eq_span _ e hew i

/-- **Weak admissibility for a central cocharacter.** Let `l` be a central cocharacter of `G` over
`E`. The pair of `b` and `l` is weakly admissible if and only if the Newton morphism of `b` is `l`,
regarded as a homomorphism from the slope protorus through the character of slope `1`. -/
theorem isWeaklyAdmissiblePair_iff_newtonHom_eq
    (hl : HopfAlgebra.IsCentralPoint (toConv l.toAlgHom)) :
    IsWeaklyAdmissiblePair v σ b (l.baseChangeCocharacter K) ↔
      SlopeProtorus.newtonHom hϖ hσϖ h =
        ((SlopeProtorus.character E 1).comp l).monoidAlgebraBaseChange L :=
  ⟨fun hadm ↦ hadm.newtonHom_eq hv hvϖ hϖ hσϖ h hl,
    isWeaklyAdmissiblePair_of_newtonHom_eq hv hvϖ hϖ hσϖ h⟩

/-- **Weak admissibility for the trivial cocharacter.** The pair of `b` and the trivial cocharacter
is weakly admissible if and only if the Newton morphism of `b` is trivial. -/
theorem isWeaklyAdmissiblePair_trivialCocharacter_iff :
    IsWeaklyAdmissiblePair v σ b (trivialCocharacter K (K ⊗[E] H)) ↔
      SlopeProtorus.newtonHom hϖ hσϖ h =
        (Bialgebra.unitBialgHom L (SlopeProtorus.CoordinateRing L)).comp
          (Bialgebra.counitBialgHom L (L ⊗[E] H)) := by
  rw [← BialgHom.baseChangeCocharacter_trivialCocharacter E H K,
    isWeaklyAdmissiblePair_iff_newtonHom_eq hv hvϖ hϖ hσϖ h,
    SlopeProtorus.character_comp_trivialCocharacter,
    BialgHom.monoidAlgebraBaseChange_unitBialgHom_comp_counitBialgHom]
  exact HopfAlgebra.isCentralPoint_one

end TauCeti
