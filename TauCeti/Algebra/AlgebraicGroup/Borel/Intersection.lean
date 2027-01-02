/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Borel.Dynamic
import TauCeti.Algebra.AlgebraicGroup.Borel.Centralizer
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.Containment
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.MaximalTorus
import TauCeti.Algebra.AlgebraicGroup.Borel.Dimension
import TauCeti.Algebra.AlgebraicGroup.Dynamic.LeviDecomposition.Tangent
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Weights
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.IdentityComponent
import TauCeti.Algebra.AlgebraicGroup.Pinning.UnipotentRadical
import TauCeti.Algebra.AlgebraicGroup.Reductive.Lie.Basic
import TauCeti.Algebra.AlgebraicGroup.Reductive.RootSpace
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.Algebra.AlgebraicGroup.Solvable.ClosedSubgroup
import TauCeti.Algebra.AlgebraicGroup.Torus.Existence
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Split
import TauCeti.Algebra.Lie.Reductive.Basic
import TauCeti.Algebra.Lie.Submodule.Finrank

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

* `TauCeti.SplitMaximalTorus.two_mul_finrank_lieSubalgebra`: `2 dim B = dim G + dim T`.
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

namespace SplitMaximalTorus

variable {k : Type u} [Field k] [CharZero k] {H : CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H] {r : ℕ}

/-- **Twice the dimension of a Borel subgroup.** In a reductive group `G` over an algebraically
closed field of characteristic zero, a Borel subgroup `B` and a maximal torus `T` satisfy
`2 dim B = dim G + dim T`. The torus need not lie in `B`. The dimensions are those of the Lie
algebras. -/
theorem two_mul_finrank_lieSubalgebra (hH : reductiveCommHopfAlgProperty k (of k H))
    (T : SplitMaximalTorus k H r) {B : HopfIdeal k H}
    (hB : HopfIdeal.IsBorelOverAlgClosed k (of k H) B) :
    2 * finrank k (B.lieSubalgebra (B := k)) =
      finrank k (Derivation k H (Bialgebra.CounitAlgebra k H k)) +
        finrank k (T.definingIdeal.lieSubalgebra (B := k)) := by
  have : IsAlgClosed k := ((HopfIdeal.isBorelOverAlgClosed_iff ..).mp hB).1
  -- All maximal tori have the same dimension, so we may replace `T` by one contained in `B`.
  obtain ⟨J, hBJ, hJ⟩ := hB.exists_isMaximalTorus_ge
  rw [HopfIdeal.IsMaximalTorus.finrank_lieSubalgebra_eq (H := of k H)
    T.isMaximalTorus_definingIdeal hJ]
  clear T
  obtain ⟨T, hT⟩ := hJ.exists_splitMaximalTorus
  rw [← hT] at hBJ ⊢
  obtain ⟨ψ, hψ, rfl⟩ := hB.exists_eq_parabolicDefiningHopfIdeal_cocharacter hH T hBJ
  -- The opposite Borel subgroup `P(ψ⁻¹)` has the same dimension as `P(ψ)`.
  have hB' := T.isBorelOverAlgClosed_parabolicDefiningHopfIdeal_cocharacter hH (ψ := ψ⁻¹)
    fun α hα h ↦ hψ α hα (by simpa using h)
  have hdim := hB'.finrank_lieSubalgebra_eq hB
  set l := T.coordinateMap.hom.cocharacter ψ
  have h₁ := Submodule.finrank_add_eq_of_isCompl
    l.isCompl_lieSubalgebra_unipotent_parabolic_oppositeCocharacter
  have h₂ := Submodule.finrank_sup_add_finrank_inf_eq
    (l.unipotentDefiningHopfIdeal.lieSubalgebra (B := k)).toSubmodule
    ((leviDefiningHopfIdeal l).lieSubalgebra (B := k)).toSubmodule
  rw [l.sup_lieSubalgebra_unipotent_levi, (l.disjoint_lieSubalgebra_unipotent_levi).eq_bot,
    finrank_bot, T.leviDefiningHopfIdeal_cocharacter_eq_definingIdeal hH hψ] at h₂
  rw [← BialgHom.cocharacter_inv] at h₁
  simp only [LieSubalgebra.finrank_toSubmodule] at h₁ h₂
  linarith

end SplitMaximalTorus

namespace reductiveCommHopfAlgProperty

variable {k : Type u} [Field k] [CharZero k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- **The intersection of two Borel subgroups is large.** If `B` and `C` are Borel subgroups of a
reductive group `G` and `T` is a maximal torus of `G`, then
`dim (Lie B ∩ Lie C) ≥ dim Lie T + dim (Lie R_u(B) ∩ Lie R_u(C))`.

Indeed `Lie B + Lie C` is orthogonal to `W = Lie R_u(B) ∩ Lie R_u(C)` for the Killing form, whose
kernel is the centre of `Lie G` and so meets `W` trivially. Hence `dim (Lie B + Lie C)` is at most
`dim G - dim W`, while `dim B + dim C = dim G + dim T`. -/
theorem finrank_lieSubalgebra_add_finrank_inf_le (hH : reductiveCommHopfAlgProperty k H)
    {B C I : HopfIdeal k H} (hB : HopfIdeal.IsBorelOverAlgClosed k H B)
    (hC : HopfIdeal.IsBorelOverAlgClosed k H C) (hI : HopfIdeal.IsMaximalTorus k H.obj I) :
    finrank k (I.lieSubalgebra (B := k)) +
        finrank k ↥((B.unipotentRadical.lieSubalgebra (B := k)).toSubmodule ⊓
          (C.unipotentRadical.lieSubalgebra (B := k)).toSubmodule) ≤
      finrank k ↥((B.lieSubalgebra (B := k)).toSubmodule ⊓
        (C.lieSubalgebra (B := k)).toSubmodule) := by
  have : IsAlgClosed k := ((HopfIdeal.isBorelOverAlgClosed_iff ..).mp hB).1
  have := hH.hasCentralRadical_lieAlgebra
  have hB' := ((HopfIdeal.isBorelOverAlgClosed_iff ..).mp hB).2.1
  have hC' := ((HopfIdeal.isBorelOverAlgClosed_iff ..).mp hC).2.1
  have := hB'.geometricallyConnected.connectedSpace
  have := hB'.geometricallySolvable.isSolvable
  have := hC'.geometricallyConnected.connectedSpace
  have := hC'.geometricallySolvable.isSolvable
  -- The Killing form is computed with maximal tori of `B` and of `C`.
  obtain ⟨J, hBJ, hJ⟩ := hB.exists_isMaximalTorus_ge
  obtain ⟨T, hT⟩ := hJ.exists_splitMaximalTorus
  obtain ⟨J', hCJ', hJ'⟩ := hC.exists_isMaximalTorus_ge
  obtain ⟨T', hT'⟩ := hJ'.exists_splitMaximalTorus
  rw [← hT] at hBJ
  rw [← hT'] at hCJ'
  let κ := killingForm k (Derivation k H (Bialgebra.CounitAlgebra k H k))
  set b := (B.lieSubalgebra (B := k)).toSubmodule with hb
  set c := (C.lieSubalgebra (B := k)).toSubmodule with hc
  set W := (B.unipotentRadical.lieSubalgebra (B := k)).toSubmodule ⊓
    (C.unipotentRadical.lieSubalgebra (B := k)).toSubmodule
  have hκ : κ.IsRefl := (LieModule.traceForm_isSymm k _ _).isRefl
  have horth : b ⊔ c ≤ κ.orthogonal W := by
    refine sup_le (fun x hx w hw ↦ ?_) (fun x hx w hw ↦ ?_)
    · exact (LieModule.traceForm_comm ..).trans
        (T.killingForm_eq_zero_of_mem_lieSubalgebra_unipotentRadical hH hBJ hx hw.1)
    · exact (LieModule.traceForm_comm ..).trans
        (T'.killingForm_eq_zero_of_mem_lieSubalgebra_unipotentRadical hH hCJ' hx hw.2)
  have hker : W ⊓ κ.orthogonal ⊤ = ⊥ := by
    refine eq_bot_iff.mpr (le_trans (inf_le_inf inf_le_left ?_)
      (hH.disjoint_lieSubalgebra_unipotentRadical_center B).le_bot)
    rw [← killingCompl_top_eq_center, LieIdeal.toSubmodule_killingCompl,
      LieSubmodule.top_toSubmodule]
  have h₁ := LinearMap.BilinForm.finrank_add_finrank_orthogonal hκ W
  rw [hker, finrank_bot] at h₁
  have h₂ := Submodule.finrank_mono horth
  have h₃ := Submodule.finrank_sup_add_finrank_inf_eq b c
  have h₄ := T.two_mul_finrank_lieSubalgebra hH hB
  have h₅ := hB.finrank_lieSubalgebra_eq hC
  rw [hT, hJ.finrank_lieSubalgebra_eq hI, ← LieSubalgebra.finrank_toSubmodule, ← hb] at h₄
  rw [← LieSubalgebra.finrank_toSubmodule, ← LieSubalgebra.finrank_toSubmodule, ← hb, ← hc] at h₅
  lia

/-- **Any two Borel subgroups of a reductive group contain a common maximal torus**, over an
algebraically closed field of characteristic zero. In Hopf ideal order, `B ≤ I` says that the
subgroup cut out by `B` contains the torus cut out by `I`. -/
theorem exists_isMaximalTorus_le_le (hH : reductiveCommHopfAlgProperty k H)
    {B C : HopfIdeal k H} (hB : HopfIdeal.IsBorelOverAlgClosed k H B)
    (hC : HopfIdeal.IsBorelOverAlgClosed k H C) :
    ∃ I : HopfIdeal k H, HopfIdeal.IsMaximalTorus k H.obj I ∧ B ≤ I ∧ C ≤ I := by
  have : IsAlgClosed k := ((HopfIdeal.isBorelOverAlgClosed_iff ..).mp hB).1
  obtain ⟨J, hJ⟩ := HopfIdeal.exists_isMaximalTorus H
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
  obtain ⟨S, hDS, hS, hSD⟩ := HopfIdeal.exists_isMaximalTorus_map_mkBialgHom D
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
  have h₁ := hH.finrank_lieSubalgebra_add_finrank_inf_le hB hC hJ
  have h₂ := Submodule.finrank_mono hU
  have h₃ := Submodule.finrank_add_le_finrank_add_finrank
    (D.unipotentRadical.lieSubalgebra (B := k)).toSubmodule (S.lieSubalgebra (B := k)).toSubmodule
  rw [hsum, hD, LieSubalgebra.finrank_toSubmodule (S.lieSubalgebra (B := k))] at h₃
  exact ⟨S, hJ.of_finrank_lieSubalgebra_le hS (by lia), hBD.trans hDS, hCD.trans hDS⟩

end reductiveCommHopfAlgProperty

end TauCeti
