/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Borel.Dynamic
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.Containment
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.MaximalTorus
import TauCeti.Algebra.AlgebraicGroup.Borel.Dimension
import TauCeti.Algebra.AlgebraicGroup.Dynamic.LeviDecomposition.Tangent
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Weights
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.IdentityComponent
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Comap
import TauCeti.Algebra.AlgebraicGroup.Reductive.Lie.Basic
import TauCeti.Algebra.AlgebraicGroup.Reductive.OppositeRoot
import TauCeti.Algebra.AlgebraicGroup.Reductive.RootSpace
import TauCeti.Algebra.AlgebraicGroup.Solvable.ClosedSubgroup
import TauCeti.Algebra.AlgebraicGroup.Torus.Characterization
import TauCeti.Algebra.AlgebraicGroup.Torus.Existence
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Split
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Diagonalizable.Basic
import TauCeti.Algebra.Lie.Reductive.Basic

/-!
# Two Borel subgroups contain a common maximal torus

Let `G` be a reductive group over an algebraically closed field of characteristic zero. This file
proves that any two Borel subgroups `B` and `C` of `G` contain a common maximal torus of `G`. This
is the geometric input of the Bruhat decomposition.

The proof counts dimensions of Lie algebras. Let `T` be a maximal torus of `B`, and write `R_u` for
the unipotent radical.

* For the Killing form of `Lie G`, adjoint weight spaces of `T` are orthogonal unless their weights
  are opposite. As no two positive roots of `B` are opposite, `Lie B` is orthogonal to
  `Lie R_u(B)`.
* The kernel of the Killing form is the centre of `Lie G`, the Lie algebra of a torus, so it meets
  `Lie R_u(B)` trivially.
* Writing `B` as the dynamic parabolic subgroup of a regular cocharacter gives
  `2 dim B = dim G + dim T`.

Together these give `dim (Lie B ∩ Lie C) ≥ dim T + dim (Lie R_u(B) ∩ Lie R_u(C))`. Now let `D` be
the identity component of `B ∩ C`, a connected solvable group with Lie algebra `Lie B ∩ Lie C`, and
let `S` be a maximal torus of `D`. Then `Lie D = Lie R_u(D) + Lie S`, and `R_u(D)` lies in both
`R_u(B)` and `R_u(C)`. Hence `dim S ≥ dim T`, so `S` is a maximal torus of `G`.

Closed subgroups are cut out by Hopf ideals of the coordinate algebra, which reverses inclusions:
`B ≤ I` says that the subgroup cut out by `B` contains the one cut out by `I`.

## Main declarations

* `TauCeti.SplitMaximalTorus.killingForm_eq_zero_of_mem_lieSubalgebra_unipotentRadical`: `Lie B` is
  orthogonal to `Lie R_u(B)` for the Killing form.
* `TauCeti.SplitMaximalTorus.two_mul_finrank_lieSubalgebra`: `2 dim B = dim G + dim T`.
* `TauCeti.reductiveCommHopfAlgProperty.disjoint_lieSubalgebra_unipotentRadical_center`:
  `Lie R_u(B)` meets the centre of `Lie G` trivially.
* `TauCeti.reductiveCommHopfAlgProperty.finrank_lieSubalgebra_add_finrank_inf_le`: the lower bound
  for the dimension of `Lie B ∩ Lie C`.
* `TauCeti.reductiveCommHopfAlgProperty.exists_isMaximalTorus_le_le`: two Borel subgroups contain a
  common maximal torus.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §14, for the statement.
* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory* (1972), §16.4, for the
  analogous argument on Borel subalgebras.
-/

public section

open CategoryTheory Module TauCeti.Cocharacter

namespace TauCeti

universe u

open FiniteTypeCommHopfAlgCat

/-- A bilinear form vanishes on two sums of submodules if it vanishes on the summands. -/
private theorem apply_eq_zero_of_mem_biSup {k V ι : Type*} [CommSemiring k] [AddCommMonoid V]
    [Module k V] (κ : V →ₗ[k] V →ₗ[k] k) {W : ι → Submodule k V} {p q : ι → Prop}
    (h : ∀ i j, p i → q j → ∀ x ∈ W i, ∀ y ∈ W j, κ x y = 0) {x y : V}
    (hx : x ∈ ⨆ i, ⨆ _ : p i, W i) (hy : y ∈ ⨆ j, ⨆ _ : q j, W j) : κ x y = 0 := by
  have hx' : (⨆ i, ⨆ _ : p i, W i) ≤ LinearMap.ker (κ.flip y) := iSup₂_le fun i hi x hx ↦ by
    have hy' : (⨆ j, ⨆ _ : q j, W j) ≤ LinearMap.ker (κ x) :=
      iSup₂_le fun j hj y hy ↦ LinearMap.mem_ker.mpr (h i j hi hj x hx y hy)
    exact LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp (hy' hy))
  exact LinearMap.mem_ker.mp (hx' hx)

namespace SplitMaximalTorus

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H] {r : ℕ}

/-- **The Lie algebra of a Borel subgroup is orthogonal to that of its unipotent radical** for the
Killing form of a reductive group. The subgroup cut out by `B` may be any connected solvable closed
subgroup containing the maximal torus. -/
theorem killingForm_eq_zero_of_mem_lieSubalgebra_unipotentRadical
    (hH : reductiveCommHopfAlgProperty k (of k H)) (T : SplitMaximalTorus k H r)
    {B : HopfIdeal k H} (hBT : B ≤ T.definingIdeal)
    [ConnectedSpace (PrimeSpectrum (quotient (of k H) B))]
    [Group.IsSolvable (WithConv (quotient (of k H) B →ₐ[k] k))]
    {x y : Derivation k H (Bialgebra.CounitAlgebra k H k)} (hx : x ∈ B.lieSubalgebra (B := k))
    (hy : y ∈ (HopfIdeal.unipotentRadical (G := of k H) B).lieSubalgebra (B := k)) :
    killingForm k (Derivation k H (Bialgebra.CounitAlgebra k H k)) x y = 0 := by
  -- The weight spaces in `Lie B` have weight zero or a positive root, and no two of these weights,
  -- one of them a root, are opposite.
  have hκ (α β) (hα : α = 0 ∨ T.IsPositiveRoot B α) (hβ : T.IsPositiveRoot B β) :
      ∀ x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd α),
        ∀ y ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd β),
          killingForm k (Dual k (Bialgebra.CotangentSpace k H)) x y = 0 := by
    refine fun x hx y hy ↦ T.killingForm_eq_zero_of_mem_adjointWeightSpace (fun h ↦ ?_) hx hy
    obtain rfl | hα := hα
    · rw [zero_add] at h
      exact ((Derivation.mem_nontrivialAdjointWeights ..).mp
        ((T.isPositiveRoot_iff B β).mp hβ).1).1 (ofAdd_eq_one.mpr h)
    · exact hα.not_neg hH hBT (eq_neg_of_add_eq_zero_right h ▸ hβ)
  rw [← LieSubalgebra.mem_toSubmodule, T.lieSubalgebra_unipotentRadical hH hBT] at hy
  obtain ⟨y, hy, rfl⟩ := hy
  rw [← LieSubalgebra.mem_toSubmodule, T.lieSubalgebra_eq_sup_iSup_isPositiveRoot hH hBT] at hx
  obtain ⟨t, ht, _, ⟨x, hx', rfl⟩, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨t, rfl⟩ := (Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k)).surjective t
  have hle : (⨆ α, ⨆ _ : T.IsPositiveRoot B α,
      Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd α)) ≤
      ⨆ α, ⨆ _ : α = 0 ∨ T.IsPositiveRoot B α,
        Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd α) :=
    iSup₂_le fun α hα ↦ le_iSup₂_of_le α (.inr hα) le_rfl
  have hmem : t + x ∈ ⨆ α, ⨆ _ : α = 0 ∨ T.IsPositiveRoot B α,
      Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd α) :=
    add_mem (Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem (.inl rfl)
      ((T.mem_adjointWeightSpace_one_iff hH).mpr ht))) (hle hx')
  have h := apply_eq_zero_of_mem_biSup _ hκ hmem hy
  rwa [← LieAlgebra.killingForm_of_equiv_apply Derivation.cotangentDualLieEquiv,
    Derivation.cotangentDualLieEquiv_apply, Derivation.cotangentDualLieEquiv_apply, map_add] at h

/-- **Twice the dimension of a Borel subgroup.** In a reductive group `G`, a Borel subgroup `B`
containing the maximal torus `T` satisfies `2 dim B = dim G + dim T`. The dimensions are those of
the Lie algebras. -/
theorem two_mul_finrank_lieSubalgebra (hH : reductiveCommHopfAlgProperty k (of k H))
    (T : SplitMaximalTorus k H r) {B : HopfIdeal k H}
    (hB : HopfIdeal.IsBorelOverAlgClosed k (of k H) B) (hBT : B ≤ T.definingIdeal) :
    2 * finrank k (B.lieSubalgebra (B := k)) =
      finrank k (Derivation k H (Bialgebra.CounitAlgebra k H k)) +
        finrank k (T.definingIdeal.lieSubalgebra (B := k)) := by
  obtain ⟨ψ, hψ, rfl⟩ := hB.exists_eq_parabolicDefiningHopfIdeal_cocharacter hH T hBT
  -- The opposite Borel subgroup `P(ψ⁻¹)` has the same dimension as `P(ψ)`.
  have hB' := T.isBorelOverAlgClosed_parabolicDefiningHopfIdeal_cocharacter hH (ψ := ψ⁻¹)
    fun α hα h ↦ hψ α hα (by simpa [DiagonalizableGroup.pairing_def] using h)
  have hdim := hB'.finrank_lieSubalgebra_eq hB
  let l := T.coordinateMap.hom.cocharacter ψ
  have h₁ := Submodule.finrank_add_eq_of_isCompl
    l.isCompl_lieSubalgebra_unipotent_parabolic_oppositeCocharacter
  have h₂ := Submodule.finrank_sup_add_finrank_inf_eq
    (l.unipotentDefiningHopfIdeal.lieSubalgebra (B := k)).toSubmodule
    ((leviDefiningHopfIdeal l).lieSubalgebra (B := k)).toSubmodule
  rw [l.sup_lieSubalgebra_unipotent_levi, (l.disjoint_lieSubalgebra_unipotent_levi).eq_bot,
    finrank_bot, T.leviDefiningHopfIdeal_cocharacter_eq_definingIdeal hH hψ] at h₂
  rw [← BialgHom.cocharacter_inv] at h₁
  -- `finrank` of a Lie subalgebra is that of its underlying submodule.
  change _ + finrank k ((parabolicDefiningHopfIdeal
    (T.coordinateMap.hom.cocharacter ψ⁻¹)).lieSubalgebra (B := k)) = _ at h₁
  change finrank k ((parabolicDefiningHopfIdeal
    (T.coordinateMap.hom.cocharacter ψ)).lieSubalgebra (B := k)) + 0 = _ +
      finrank k (T.definingIdeal.lieSubalgebra (B := k)) at h₂
  lia

end SplitMaximalTorus

namespace reductiveCommHopfAlgProperty

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {H : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- In a reductive group `G`, the Lie algebra of the unipotent radical of a closed subgroup meets
the centre of `Lie G` trivially: the centre is the Lie algebra of the solvable radical of `G`, which
is a torus. -/
theorem disjoint_lieSubalgebra_unipotentRadical_center (hH : reductiveCommHopfAlgProperty k H)
    (B : HopfIdeal k H) :
    Disjoint (B.unipotentRadical.lieSubalgebra (B := k)).toSubmodule
      (LieAlgebra.center k (Derivation k H (Bialgebra.CounitAlgebra k H k))).toSubmodule := by
  have := hH.hasCentralRadical_lieAlgebra
  have := hH.geometricallyConnected.connectedSpace
  have hJ : DiagonalizableGroup.groupLikeSpannedProperty k
      (quotient H (solvableRadicalDefiningIdeal H)) :=
    (torusCommHopfAlgProperty.split k _ hH.torus_solvableRadical).groupLikeSpanned k _
  convert HopfIdeal.disjoint_lieSubalgebra_unipotentRadical B hJ using 1
  rw [← LieAlgebra.radical_eq_center, ← lieIdeal_solvableRadicalDefiningIdeal_eq_radical H,
    ← (isNormal_solvableRadicalDefiningIdeal H).lieIdeal_toLieSubalgebra (B := k)]
  rfl

/-- **The intersection of two Borel subgroups is large.** If `B` and `C` are Borel subgroups of a
reductive group and `T` is a maximal torus of `B`, then
`dim (Lie B ∩ Lie C) ≥ dim Lie T + dim (Lie R_u(B) ∩ Lie R_u(C))`.

Indeed `Lie B + Lie C` is orthogonal to `W = Lie R_u(B) ∩ Lie R_u(C)` for the Killing form, whose
kernel is the centre of `Lie G` and so meets `W` trivially. Hence `dim (Lie B + Lie C)` is at most
`dim G - dim W`, while `dim B + dim C = dim G + dim T`. -/
theorem finrank_lieSubalgebra_add_finrank_inf_le (hH : reductiveCommHopfAlgProperty k H)
    {B C I : HopfIdeal k H} (hB : HopfIdeal.IsBorelOverAlgClosed k H B)
    (hC : HopfIdeal.IsBorelOverAlgClosed k H C) (hI : HopfIdeal.IsMaximalTorus k H.obj I)
    (hBI : B ≤ I) :
    finrank k (I.lieSubalgebra (B := k)) +
        finrank k ↥((B.unipotentRadical.lieSubalgebra (B := k)).toSubmodule ⊓
          (C.unipotentRadical.lieSubalgebra (B := k)).toSubmodule) ≤
      finrank k ↥((B.lieSubalgebra (B := k)).toSubmodule ⊓
        (C.lieSubalgebra (B := k)).toSubmodule) := by
  have := hH.hasCentralRadical_lieAlgebra
  have hB' := ((HopfIdeal.isBorelOverAlgClosed_iff ..).mp hB).2.1
  have hC' := ((HopfIdeal.isBorelOverAlgClosed_iff ..).mp hC).2.1
  have := hB'.geometricallyConnected.connectedSpace
  have := hB'.geometricallySolvable.isSolvable
  have := hC'.geometricallyConnected.connectedSpace
  have := hC'.geometricallySolvable.isSolvable
  obtain ⟨T, hT⟩ := hI.exists_splitMaximalTorus
  obtain ⟨J, hCJ, hJ⟩ := hC.exists_isMaximalTorus_ge
  obtain ⟨T', hT'⟩ := hJ.exists_splitMaximalTorus
  let κ := killingForm k (Derivation k H (Bialgebra.CounitAlgebra k H k))
  let b := (B.lieSubalgebra (B := k)).toSubmodule
  let c := (C.lieSubalgebra (B := k)).toSubmodule
  let W := (B.unipotentRadical.lieSubalgebra (B := k)).toSubmodule ⊓
    (C.unipotentRadical.lieSubalgebra (B := k)).toSubmodule
  have hκ : κ.IsRefl := (LieModule.traceForm_isSymm k _ _).isRefl
  have horth : b ⊔ c ≤ κ.orthogonal W := by
    refine sup_le (fun x hx w hw ↦ ?_) (fun x hx w hw ↦ ?_)
    · exact (LieModule.traceForm_comm ..).trans
        (T.killingForm_eq_zero_of_mem_lieSubalgebra_unipotentRadical hH (hBI.trans_eq hT.symm)
          hx hw.1)
    · exact (LieModule.traceForm_comm ..).trans
        (T'.killingForm_eq_zero_of_mem_lieSubalgebra_unipotentRadical hH (hCJ.trans_eq hT'.symm)
          hx hw.2)
  have hker : W ⊓ κ.orthogonal ⊤ = ⊥ := by
    refine eq_bot_iff.mpr (le_trans (inf_le_inf inf_le_left ?_)
      (hH.disjoint_lieSubalgebra_unipotentRadical_center B).le_bot)
    rw [← killingCompl_top_eq_center]
    exact le_rfl
  have h₁ := LinearMap.BilinForm.finrank_add_finrank_orthogonal hκ W
  rw [hker, finrank_bot] at h₁
  have h₂ := Submodule.finrank_mono horth
  have h₃ := Submodule.finrank_sup_add_finrank_inf_eq b c
  have h₄ : 2 * finrank k b = _ :=
    T.two_mul_finrank_lieSubalgebra hH hB (hBI.trans_eq hT.symm)
  rw [hT] at h₄
  have h₅ : finrank k b = finrank k c := hB.finrank_lieSubalgebra_eq hC
  change _ + finrank k W ≤ finrank k ↥(b ⊓ c)
  lia

omit [IsAlgClosed k] [CharZero k] in
/-- Every closed subgroup `D` contains a torus `S` that is a maximal torus of `D`. -/
private theorem exists_torus_isMaximalTorus_map (D : HopfIdeal k H) :
    ∃ S : HopfIdeal k H, D ≤ S ∧ torusCommHopfAlgProperty k (quotient H S) ∧
      HopfIdeal.IsMaximalTorus k (quotient H D).obj
        (S.map (Bialgebra.Quotient.mkBialgHom (R := k) D.toIdeal)) := by
  obtain ⟨S, hS⟩ := HopfIdeal.exists_isMaximalTorus (quotient H D)
  have hπ := CommHopfAlgCat.mkQuotient_surjective H.obj D
  refine ⟨S.comapOfSurjective (CommHopfAlgCat.mkQuotient H.obj D).hom hπ,
    CommHopfAlgCat.le_comapOfSurjective_mkQuotient _, ?_, ?_⟩
  · let e : quotient H (S.comapOfSurjective (CommHopfAlgCat.mkQuotient H.obj D).hom hπ) ≅
        quotient (quotient H D) S :=
      ObjectProperty.isoMk _ ((CommHopfAlgCat.mkQuotient H.obj D).quotientIsoOfSurjective hπ S)
    exact (torusCommHopfAlgProperty k).prop_of_iso e.symm hS.torus
  · convert hS
    exact S.map_comapOfSurjective _ hπ

/-- **Any two Borel subgroups of a reductive group contain a common maximal torus**, over an
algebraically closed field of characteristic zero. In Hopf ideal order, `B ≤ I` says that the
subgroup cut out by `B` contains the torus cut out by `I`. -/
theorem exists_isMaximalTorus_le_le (hH : reductiveCommHopfAlgProperty k H)
    {B C : HopfIdeal k H} (hB : HopfIdeal.IsBorelOverAlgClosed k H B)
    (hC : HopfIdeal.IsBorelOverAlgClosed k H C) :
    ∃ I : HopfIdeal k H, HopfIdeal.IsMaximalTorus k H.obj I ∧ B ≤ I ∧ C ≤ I := by
  obtain ⟨J, hBJ, hJ⟩ := hB.exists_isMaximalTorus_ge
  have hB' := ((HopfIdeal.isBorelOverAlgClosed_iff ..).mp hB).2.1
  have hC' := ((HopfIdeal.isBorelOverAlgClosed_iff ..).mp hC).2.1
  have := hB'.geometricallyConnected.connectedSpace
  have := hB'.geometricallySolvable.isSolvable
  have := hC'.geometricallyConnected.connectedSpace
  have := hC'.geometricallySolvable.isSolvable
  -- Let `D` be the identity component of the intersection, and `S` a maximal torus of `D`.
  let D := (B ⊔ C).identityComponent
  have hBD : B ≤ D := le_sup_left.trans (B ⊔ C).le_identityComponent
  have hCD : C ≤ D := le_sup_right.trans (B ⊔ C).le_identityComponent
  have := (B ⊔ C).geometricallyConnected_identityComponent.connectedSpace
  have : Group.IsSolvable (WithConv (quotient H D →ₐ[k] k)) :=
    (geometricallySolvablePointsCommHopfAlgProperty_of_surjective k
      (CommHopfAlgCat.quotientMapOfLe H.obj hBD) (CommHopfAlgCat.quotientMapOfLe_surjective _ _)
      hB'.geometricallySolvable).isSolvable
  have : IsReduced (quotient H B) := HopfAlgebra.isReduced_of_charZero k _
  have : IsReduced (quotient H C) := HopfAlgebra.isReduced_of_charZero k _
  have : IsReduced (quotient H D) := HopfAlgebra.isReduced_of_charZero k _
  obtain ⟨S, hDS, hS, hSD⟩ := exists_torus_isMaximalTorus_map D
  -- `Lie D = Lie B ∩ Lie C` is the sum of `Lie S` and `Lie R_u(D)`, and `R_u(D)` lies in both
  -- unipotent radicals. So the bound on the dimension of the intersection gives `dim S ≥ dim J`.
  have hD : (D.lieSubalgebra (B := k)).toSubmodule =
      (B.lieSubalgebra (B := k)).toSubmodule ⊓ (C.lieSubalgebra (B := k)).toSubmodule := by
    rw [HopfIdeal.lieSubalgebra_identityComponent]
    ext d
    exact HopfIdeal.mem_lieSubalgebra_sup_iff B C d
  have hsum := hSD.lieSubalgebra_unipotentRadical_sup_eq_lieSubalgebra hDS
  have hU : (D.unipotentRadical.lieSubalgebra (B := k)).toSubmodule ≤
      (B.unipotentRadical.lieSubalgebra (B := k)).toSubmodule ⊓
        (C.unipotentRadical.lieSubalgebra (B := k)).toSubmodule :=
    le_inf
      (HopfIdeal.lieSubalgebra_antitone (HopfIdeal.unipotentRadical_le_of_smoothUnipotent
        (hBD.trans D.le_unipotentRadical) D.smoothUnipotent_unipotentRadical))
      (HopfIdeal.lieSubalgebra_antitone (HopfIdeal.unipotentRadical_le_of_smoothUnipotent
        (hCD.trans D.le_unipotentRadical) D.smoothUnipotent_unipotentRadical))
  have h₁ := hH.finrank_lieSubalgebra_add_finrank_inf_le hB hC hJ hBJ
  have h₂ := Submodule.finrank_mono hU
  have h₃ := Submodule.finrank_add_le_finrank_add_finrank
    (D.unipotentRadical.lieSubalgebra (B := k)).toSubmodule (S.lieSubalgebra (B := k)).toSubmodule
  rw [hsum, hD] at h₃
  change _ ≤ _ + finrank k (S.lieSubalgebra (B := k)) at h₃
  exact ⟨S, hJ.of_finrank_lieSubalgebra_le hS (by lia), hBD.trans hDS, hCD.trans hDS⟩

end reductiveCommHopfAlgProperty

end TauCeti
