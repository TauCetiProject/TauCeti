/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.Center
public import TauCeti.Algebra.Lie.Current.OrderQuotient.Arc
public import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Symbol
public import TauCeti.RingTheory.LaurentSeries.CoordinateAlgebra.PoleOrder
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.Topology.UniformSpace.CompleteSeparated
import TauCeti.Algebra.Lie.Current.OrderQuotient.Symbol

/-!
# Topological generators of the completed center from their symbols

Let `L` be a Lie algebra over a field `K`, let `Û = lim_N U / I_N` be the completed enveloping
algebra, at a central value `a`, of the residue central extension `ĝ` of `L((t))` attached to an
invariant symmetric form `Φ`, and let `Z` be the center of `Û`. The associated graded of `U / I_N`
for the PBW filtration is the arc algebra of `S(L)`
(`TauCeti.CurrentAlgebra.orderExtensionArcEquiv`), and the symbol of an element of `Z` is there an
invariant of the formal currents `L⟦u⟧`
(`TauCeti.CurrentAlgebra.orderExtensionArcEquiv_symbol_mem_currentInvariants`).

**Series with jet symbols.** Let `Sᵢ(t) = ∑ⱼ s i j tʲ`, for `i` in a type `ι`, be series of elements
of `Z`, and let `P i` be elements of `S(L)`. We say that the series have the jet symbols
`P i` in degrees `d i` (`TauCeti.CurrentAlgebra.HasJetSymbols`) if in every quotient `U / I_N` the
coefficient `s i j` vanishes for `j < -d i N`, and the coefficient `s i (k - d i N)` has as symbol
the jet coordinate `(P i)⁽ᵏ⁾`. An example is the series of Segal--Sugawara modes at the critical
level, with the quadratic Casimir element as jet symbol, see
`TauCeti.Algebra.Lie.Current.Sugawara.Independence`.

**The comparison.** If `ι` is finite, then for such series there is a continuous homomorphism

`lim_N K[q_(i,j) : j ≥ -N] → Z`,  `q_(i,j) ↦ s i j`,

from the coordinate algebra of the `ι`-tuples of Laurent series
(`TauCeti.CurrentAlgebra.HasJetSymbols.centerHom`).

* If the jet coordinates `(P i)⁽ᵏ⁾` are algebraically independent, then it is a homeomorphism onto a
  closed subalgebra, and an element of the coordinate algebra goes to `Z ∩ ker (Û → U / I_N)`
  exactly when its projection to `K[q_(i,j) : j ≥ -d i N]` is zero.
* If in addition the `(P i)⁽ᵏ⁾` generate the invariants of the formal currents on arcs, then it is
  an isomorphism of topological algebras. The image of `Z` in `U / I_N` is then the polynomial ring
  on the `s i j` with `j ≥ -d i N`, and the continuous characters of `Z` with values in a discrete
  commutative `K`-algebra `R` are the `ι`-tuples of Laurent series over `R`.

**Method.** Independence of the symbols gives independence modulo each `I_N`. For generation, the
symbol of an element of `Z` modulo `I_N` is a polynomial in the symbols of the `s i j`; subtracting
the same polynomial in the `s i j` lowers the filtration degree. So `Z` is generated modulo each
`Z ∩ ker (Û → U / I_N)`, although the filtration degrees of the approximations of an element of `Z`
may be unbounded as `N` grows. Hence the polynomials in the `s i j` are dense in `Z`. This holds for
any type `ι`; finiteness is assumed only from the homomorphism of the comparison onwards. Its image
is then dense, and it is closed because the coordinate algebra is complete.

## Main definitions

* `TauCeti.CurrentAlgebra.HasJetSymbols`: series of central elements with prescribed jet symbols.
* `TauCeti.CurrentAlgebra.HasJetSymbols.centerHom`: the homomorphism `q_(i,j) ↦ s i j`.
* `TauCeti.CurrentAlgebra.HasJetSymbols.centerEquiv`: the same map as an isomorphism of topological
  algebras.
* `TauCeti.CurrentAlgebra.HasJetSymbols.centerStage`: the homomorphism from `Z` onto the polynomial
  ring in the `q_(i,j)` with `j ≥ -d i N`.
* `TauCeti.CurrentAlgebra.HasJetSymbols.centralCharacter`,
  `TauCeti.CurrentAlgebra.HasJetSymbols.centralCharacterEquiv`: the central character of a tuple of
  Laurent series, and the bijection with the continuous characters.

## Main results

* `TauCeti.CurrentAlgebra.HasJetSymbols.centerHom_mem_centerOrderIdeal_iff`,
  `TauCeti.CurrentAlgebra.HasJetSymbols.isClosedEmbedding_centerHom`: the homomorphism matches the
  filtrations and is a closed embedding.
* `TauCeti.CurrentAlgebra.HasJetSymbols.algebraicIndependent`: the `s i j` are algebraically
  independent.
* `TauCeti.CurrentAlgebra.HasJetSymbols.exists_sub_aeval_mem`,
  `TauCeti.CurrentAlgebra.HasJetSymbols.exists_sub_centerHom_mem`: generation modulo each
  `Z ∩ ker (Û → U / I_N)`.
* `TauCeti.CurrentAlgebra.HasJetSymbols.dense_adjoin_range_of_currentInvariants_le`: density of the
  polynomials in the `s i j`.
* `TauCeti.CurrentAlgebra.HasJetSymbols.centerHom_bijective`: the comparison theorem.
* `TauCeti.CurrentAlgebra.HasJetSymbols.centerStage_eq_zero_iff`: the kernel of the stage `N` is
  `Z ∩ ker (Û → U / I_N)`.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge University Press, 2007, §3.3 for
  the symbols of central elements, and §4.3.2, Proposition 4.3.4 and Lemma 4.3.5, for the center of
  the completed enveloping algebra as a completed polynomial algebra.
-/

public section

noncomputable section

open scoped TensorProduct
open LieAlgebra TauCeti.UniversalEnvelopingAlgebra MvPolynomial
open LieAlgebra.ofTwoCocycle (centralElement envelopingι envelopingι_apply)

namespace TauCeti.CurrentAlgebra

open HasseSchmidtAlgebra

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  {Φ : LinearMap.BilinForm K L} {hΦ : Φ.lieInvariant L} {hΦs : Φ.IsSymm} {a : K}

local notation "c" => twoCocycleOfBilinear K L Φ hΦ hΦs
local notation "E" => LieAlgebra.ofTwoCocycle c
local notation "B" => orderExtensionLieSubalgebra Φ hΦ hΦs
local notation "Û" => CompletedEnveloping Φ hΦ hΦs a
local notation "Z" => Subalgebra.center K Û

/-! ### Series of central elements with prescribed symbols -/

/-- The kernel of `Û → U / I_N` is stable under right multiplication by the images of the currents
`x tᵐ`, `m ≥ 0`. -/
private theorem mul_comp_mk_ι_mem_completedOrderLeftIdeal {N : ℕ} (m : ℕ) (x : L) (y : Û)
    (hy : y ∈ completedOrderLeftIdeal Φ hΦ hΦs a N) :
    y * (toCompletedEnveloping Φ hΦ hΦs a).comp (CentralQuotient.mk (centralElement c) a)
        (UniversalEnvelopingAlgebra.ι K
          (ofProd c (HahnSeries.single (m : ℤ) (1 : K) ⊗ₜ[K] x, 0))) ∈
      completedOrderLeftIdeal Φ hΦ hΦs a N := by
  have := mul_toCompletedEnveloping_envelopingι_mem_completedOrderLeftIdeal
    (single_tmul_mem_orderSubmodule K L (Int.natCast_nonneg m) 1 x) hy
  simpa [envelopingι_apply, CentralQuotient.ι_apply] using this

variable {ι : Type*} {P : ι → SymmetricAlgebra K L} {d : ι → ℕ}

variable (P d) in
/-- **Series of central elements with prescribed symbols.** Let `s i j`, for `i : ι` and `j : ℤ`, be
elements of the center of `Û`, regarded as the coefficients of the series `Sᵢ(t) = ∑ⱼ s i j tʲ`, and
let `P i` be elements of `S(L)`. The series `Sᵢ` *has the jet symbol* `P i` *in degree* `d i` if for
every `N` its coefficients in degrees below `-d i N` vanish in `U / I_N`, and its coefficient in
degree `k - d i N`, for `k ≥ 0`, is represented there by an element of `U(ĝ)` of filtration degree
`d i` whose symbol, read in the arc algebra of `S(L)`, is the jet coordinate `(P i)⁽ᵏ⁾`.

This is the relation between a normally ordered polynomial in the currents and the polynomial `P i`
from which it is formed. -/
structure HasJetSymbols (s : ι → ℤ → Z) : Prop where
  /-- The coefficients in degrees below `-d i N` vanish in `U / I_N`. -/
  mem_centerOrderIdeal (i : ι) (N : ℕ) {j : ℤ} (hj : j < -((d i * N : ℕ) : ℤ)) :
    s i j ∈ centerOrderIdeal Φ hΦ hΦs a N
  /-- The symbol of the coefficient in degree `k - d i N` in `U / I_N` is `(P i)⁽ᵏ⁾`. -/
  exists_symbol (i : ι) (N k : ℕ) : ∃ w : pbwFiltration K E (d i),
    (s i (k - (d i * N : ℕ)) : Û) - toCompletedEnveloping Φ hΦ hΦs a
        (CentralQuotient.mk (centralElement c) a w) ∈ completedOrderLeftIdeal Φ hΦ hΦs a N ∧
      orderExtensionArcEquiv Φ hΦ hΦs N
        (SymmetricAlgebra.map K (B N).toSubmodule.mkQ (pbwSymbol K E (d i) w)) =
          jetCoord K ⊤ (P i) k

namespace HasJetSymbols

variable {s : ι → ℤ → Subalgebra.center K (CompletedEnveloping Φ hΦ hΦs a)}

/-- The jet coordinates of a symbol are invariant under the formal currents. -/
theorem jetCoord_mem_currentInvariants (h : HasJetSymbols P d s) (i : ι) (k : ℕ) :
    jetCoord K ⊤ (P i) k ∈
      ArcAlgebra.currentInvariants (SymmetricAlgebra.lieModuleDerivation K L L) := by
  obtain ⟨w, hw, hsymb⟩ := h.exists_symbol i 0 k
  exact hsymb ▸ orderExtensionArcEquiv_symbol_mem_currentInvariants
    (f := (toCompletedEnveloping Φ hΦ hΦs a).comp (CentralQuotient.mk (centralElement c) a))
    (fun _ hu ↦ by
      rwa [AlgHom.comp_apply, toCompletedEnveloping_mk_mem_completedOrderLeftIdeal_iff] at hu)
    mul_comp_mk_ι_mem_completedOrderLeftIdeal
    (fun _ _ ↦ (commute_iff_eq _ _).2 (Subalgebra.mem_center_iff.1 (s i _).property _).symm) w
    (by rwa [AlgHom.comp_apply])

/-- If the jet coordinates of the symbols are algebraically independent, then the degrees are
positive: a symbol of degree zero is a constant. -/
theorem degree_pos (h : HasJetSymbols P d s)
    (hP : AlgebraicIndependent K fun p : ι × ℕ ↦ jetCoord K ⊤ (P p.1) p.2) (i : ι) : 0 < d i := by
  refine Nat.pos_of_ne_zero fun hd ↦ hP.transcendental (i, 0) ?_
  obtain ⟨w, -, hsymb⟩ := h.exists_symbol i 0 0
  revert w
  rw [hd]
  rintro ⟨w, hw⟩ hsymb
  obtain ⟨r, rfl⟩ := Submodule.mem_one.1 (pbwFiltration_zero K E ▸ hw)
  have hr : (⟨algebraMap K _ r, hw⟩ : pbwFiltration K E 0) =
      r • ⟨1, one_mem_pbwFiltration K E 0⟩ := Subtype.ext (Algebra.algebraMap_eq_smul_one r)
  simp only [hr, map_smul, pbwSymbol_one, ← Algebra.algebraMap_eq_smul_one,
    AlgHom.commutes, AlgEquiv.commutes] at hsymb
  exact hsymb ▸ isAlgebraic_algebraMap r

/-! ### Independence -/

/-- **Independence from symbols.** If the jet coordinates of the symbols are algebraically
independent, then no nonzero polynomial in the coefficients `s i j` with `j ≥ -d i N` vanishes in
`U / I_N`. -/
theorem aeval_mem_centerOrderIdeal_iff (h : HasJetSymbols P d s)
    (hP : AlgebraicIndependent K fun p : ι × ℕ ↦ jetCoord K ⊤ (P p.1) p.2) {N : ℕ}
    {p : MvPolynomial (LaurentCoordinateAlgebra.MultiStageIndex fun i ↦ d i * N) K} :
    aeval (fun p : LaurentCoordinateAlgebra.MultiStageIndex fun i ↦ d i * N ↦
      s p.val.1 p.val.2) p ∈ centerOrderIdeal Φ hΦ hΦs a N ↔ p = 0 := by
  rw [mem_centerOrderIdeal_iff_coe_mem]
  -- the coefficient with index `(i, j)` has the symbol of index `(i, j + d i N)`
  choose w hw hsymb using fun p : LaurentCoordinateAlgebra.MultiStageIndex fun i ↦ d i * N ↦
    h.exists_symbol p.val.1 N (p.val.2 + (d p.val.1 * N : ℕ)).toNat
  refine LieCharacter.aeval_mem_iff_eq_zero_of_algebraicIndependent (orderCharacter Φ hΦ hΦs a N)
    (f := (toCompletedEnveloping Φ hΦ hΦs a).comp (CentralQuotient.mk (centralElement c) a))
    (I := completedOrderLeftIdeal Φ hΦ hΦs a N)
    (fun _ ↦ toCompletedEnveloping_mk_mem_completedOrderLeftIdeal_iff.1) _ (fun p ↦ d p.val.1)
    w (fun p ↦ ?_) (.of_comp (orderExtensionArcEquiv Φ hΦ hΦs N).toAlgHom ?_)
  · have hj : ((p.val.2 + (d p.val.1 * N : ℕ)).toNat : ℤ) - (d p.val.1 * N : ℕ) = p.val.2 := by
      have := p.property
      dsimp only at this
      omega
    simpa only [AlgHom.comp_apply, hj] using hw p
  · convert hP.comp (fun p : LaurentCoordinateAlgebra.MultiStageIndex fun i ↦ d i * N ↦
      (p.val.1, (p.val.2 + (d p.val.1 * N : ℕ)).toNat)) ?_ using 1
    · exact funext hsymb
    · rintro ⟨⟨i, j⟩, hj⟩ ⟨⟨i', j'⟩, hj'⟩ hij
      obtain ⟨rfl, hij⟩ := Prod.ext_iff.1 hij
      dsimp only at hj hj' hij
      exact Subtype.ext (Prod.ext rfl (by dsimp only; omega))

/-! ### Generation by polynomials -/

/-- **Generation from symbols.** If the jet coordinates of the symbols generate the invariants on
arcs, then every element of the center agrees modulo each `Z ∩ ker (Û → U / I_N)` with a polynomial
in the coefficients `s i j`. -/
theorem exists_sub_aeval_mem (h : HasJetSymbols P d s)
    (hL : ArcAlgebra.currentInvariants (SymmetricAlgebra.lieModuleDerivation K L L) ≤
      Algebra.adjoin K (Set.range fun p : ι × ℕ ↦ jetCoord K ⊤ (P p.1) p.2)) (z : Z) (N : ℕ) :
    ∃ p : MvPolynomial (ι × ℤ) K,
      z - aeval (fun p : ι × ℤ ↦ s p.1 p.2) p ∈ centerOrderIdeal Φ hΦ hΦs a N := by
  choose w hw hsymb using fun p : ι × ℕ ↦ h.exists_symbol p.1 N p.2
  obtain ⟨b, hb⟩ := exists_sub_toCompletedEnveloping_mem (z : Û) N
  obtain ⟨u, rfl⟩ := CentralQuotient.mk_surjective (centralElement c) a b
  obtain ⟨p, hp⟩ := exists_sub_aeval_mem_of_currentInvariants_le
    (f := (toCompletedEnveloping Φ hΦ hΦs a).comp (CentralQuotient.mk (centralElement c) a))
    (I := completedOrderLeftIdeal Φ hΦ hΦs a N)
    (fun _ ↦ by rw [AlgHom.comp_apply, toCompletedEnveloping_mk_mem_completedOrderLeftIdeal_iff])
    mul_comp_mk_ι_mem_completedOrderLeftIdeal
    (fun p : ι × ℕ ↦ s p.1 (p.2 - (d p.1 * N : ℕ))) (fun p ↦ d p.1) w hw
    (by simpa only [hsymb] using hL) z (u := u) (by rwa [AlgHom.comp_apply])
  refine ⟨rename (fun p : ι × ℕ ↦ (p.1, (p.2 - (d p.1 * N : ℕ) : ℤ))) p, ?_⟩
  rw [mem_centerOrderIdeal_iff_coe_mem, aeval_rename]
  exact hp

/-- **Density from symbols.** If the jet coordinates of the symbols generate the invariants on arcs,
then the polynomials in the coefficients `s i j` are dense in the center. The family of series may
be infinite. -/
theorem dense_adjoin_range_of_currentInvariants_le (h : HasJetSymbols P d s)
    (hL : ArcAlgebra.currentInvariants (SymmetricAlgebra.lieModuleDerivation K L L) ≤
      Algebra.adjoin K (Set.range fun p : ι × ℕ ↦ jetCoord K ⊤ (P p.1) p.2)) :
    Dense (Algebra.adjoin K (Set.range fun p : ι × ℤ ↦ s p.1 p.2) : Set Z) := fun z ↦
  (mem_closure_iff_nhds_basis ((hasBasis_nhds_zero_center Φ hΦ hΦs a).nhds_of_zero z)).2 fun N _ ↦
    have ⟨p, hp⟩ := h.exists_sub_aeval_mem hL z N
    ⟨_, (Algebra.adjoin_range_eq_range_aeval K _).ge ⟨p, rfl⟩, by simpa using neg_mem hp⟩

/-! ### The homomorphism from the coordinate algebra -/

variable [Finite ι]

/-- The coefficients `s i j` tend to zero in the center as `j → -∞`, uniformly in `i`. -/
theorem exists_forall_lt_mem_of_mem_nhds (h : HasJetSymbols P d s) (V : Set Z) (hV : V ∈ nhds 0) :
    ∃ M : ℕ, ∀ i, ∀ j < -(M : ℤ), s i j ∈ V := by
  obtain ⟨N, -, hN⟩ := (hasBasis_nhds_zero_center Φ hΦ hΦs a).mem_iff.1 hV
  obtain ⟨M, hM⟩ := Set.finite_range (fun i ↦ d i * N) |>.bddAbove
  refine ⟨M, fun i j hj ↦ hN (h.mem_centerOrderIdeal i N (hj.trans_le ?_))⟩
  exact neg_le_neg (Int.ofNat_le.2 (hM ⟨i, rfl⟩))

/-- **The homomorphism to the center defined by series of central elements**: the continuous
homomorphism from the coordinate algebra of `ι`-tuples of Laurent series `(qᵢ)` to the center of `Û`
which sends the coordinate `q_(i,j)` to `s i j`. -/
def centerHom (h : HasJetSymbols P d s) : LaurentCoordinateAlgebra ι K →ₐ[K] Z :=
  LaurentCoordinateAlgebra.lift s h.exists_forall_lt_mem_of_mem_nhds

@[simp]
theorem centerHom_coord (h : HasJetSymbols P d s) (i : ι) (j : ℤ) :
    h.centerHom (LaurentCoordinateAlgebra.coord i j) = s i j :=
  LaurentCoordinateAlgebra.lift_coord _ i j

theorem continuous_centerHom (h : HasJetSymbols P d s) : Continuous h.centerHom :=
  LaurentCoordinateAlgebra.continuous_lift _

/-- **The filtration of the center on the generators.** If the jet coordinates of the symbols are
algebraically independent, then the image of `x` in the center vanishes in `U / I_N` exactly when
the projection of `x` to the polynomial ring `K[q_(i,j) : j ≥ -d i N]` is zero. -/
theorem centerHom_mem_centerOrderIdeal_iff (h : HasJetSymbols P d s)
    (hP : AlgebraicIndependent K fun p : ι × ℕ ↦ jetCoord K ⊤ (P p.1) p.2) {N : ℕ}
    {x : LaurentCoordinateAlgebra ι K} :
    h.centerHom x ∈ centerOrderIdeal Φ hΦ hΦs a N ↔
      LaurentCoordinateAlgebra.multiProj (fun i ↦ d i * N) x = 0 := by
  have hclosed : IsClosed (centerOrderIdeal Φ hΦ hΦs a N : Set Z) := by
    convert (isClosed_completedOrderLeftIdeal Φ hΦ hΦs a N).preimage continuous_subtypeVal using 1
    exact Set.ext fun z ↦ mem_centerOrderIdeal_iff_coe_mem
  -- for the commutative ring structure of the center, which is not reducibly equal to that of the
  -- subalgebra, the continuity of the subtraction has to be derived from `IsTopologicalRing`
  have : @ContinuousSub Z _ (CommRing.toRing (α := Z)).toSub :=
    @IsTopologicalAddGroup.to_continuousSub Z _ _ IsTopologicalRing.isTopologicalAddGroup
  -- modulo the closed ideal, the homomorphism is a polynomial substitution
  have hsub := LaurentCoordinateAlgebra.sub_aeval_multiProj_mem hclosed h.continuous_centerHom
    (d := fun i ↦ d i * N) (fun i j hj ↦ by
      rw [centerHom_coord]
      exact h.mem_centerOrderIdeal i N hj) x
  simp only [centerHom_coord] at hsub
  rw [← h.aeval_mem_centerOrderIdeal_iff hP]
  exact ⟨fun hx ↦ (Submodule.sub_mem_iff_right _ hx).1 hsub,
    fun hx ↦ (Submodule.sub_mem_iff_left _ hx).1 hsub⟩

/-- An element of the coordinate algebra whose image vanishes in `U / I_N` is zero in the stage
`N`. -/
private theorem proj_eq_zero_of_centerHom_mem (h : HasJetSymbols P d s)
    (hP : AlgebraicIndependent K fun p : ι × ℕ ↦ jetCoord K ⊤ (P p.1) p.2) {N : ℕ}
    {x : LaurentCoordinateAlgebra ι K} (hx : h.centerHom x ∈ centerOrderIdeal Φ hΦ hΦs a N) :
    LaurentCoordinateAlgebra.proj N x = 0 := by
  rw [← LaurentCoordinateAlgebra.multiProj_const]
  exact LaurentCoordinateAlgebra.multiProj_eq_zero_of_le
    (fun i ↦ Nat.le_mul_of_pos_left N (h.degree_pos hP i))
    ((h.centerHom_mem_centerOrderIdeal_iff hP).1 hx)

/-- If the jet coordinates of the symbols are algebraically independent, then the homomorphism to
the center is injective. -/
theorem centerHom_injective (h : HasJetSymbols P d s)
    (hP : AlgebraicIndependent K fun p : ι × ℕ ↦ jetCoord K ⊤ (P p.1) p.2) :
    Function.Injective h.centerHom :=
  (injective_iff_map_eq_zero _).2 fun _ hx ↦ LaurentCoordinateAlgebra.ext fun _ ↦
    (h.proj_eq_zero_of_centerHom_mem hP (hx ▸ zero_mem _)).trans (map_zero _).symm

/-- **Topologically free generators.** If the jet coordinates of the symbols are algebraically
independent, then the homomorphism from the coordinate algebra of tuples of Laurent series to the
center is a homeomorphism onto its image, which is closed. -/
theorem isClosedEmbedding_centerHom (h : HasJetSymbols P d s)
    (hP : AlgebraicIndependent K fun p : ι × ℕ ↦ jetCoord K ⊤ (P p.1) p.2) :
    Topology.IsClosedEmbedding h.centerHom := by
  have hind : Topology.IsInducing h.centerHom := by
    refine IsTopologicalAddGroup.isInducing_iff_nhds_zero.2 (le_antisymm ?_ ?_)
    · simpa using (h.continuous_centerHom.tendsto 0).le_comap
    · exact (((hasBasis_nhds_zero_center Φ hΦ hΦs a).comap _).le_basis_iff
        LaurentCoordinateAlgebra.hasBasis_nhds_zero).2 fun N _ ↦
          ⟨N, trivial, fun x hx ↦ h.proj_eq_zero_of_centerHom_mem hP hx⟩
  -- the additive group of `Z` is here that of the subalgebra; the instance in
  -- `TauCeti.Topology.Algebra.Algebra.Center` is for the commutative ring structure of the center,
  -- which is not reducibly equal to it
  have : IsUniformAddGroup Z := (Z).toSubring.toAddSubgroup.isUniformAddGroup
  exact ⟨⟨hind, h.centerHom_injective hP⟩,
    (AddMonoidHom.isUniformInducing_of_isInducing hind).isComplete_range.isClosed⟩

omit [Finite ι] in
/-- If the jet coordinates of the symbols are algebraically independent, then so are the central
elements `s i j`. -/
theorem algebraicIndependent (h : HasJetSymbols P d s)
    (hP : AlgebraicIndependent K fun p : ι × ℕ ↦ jetCoord K ⊤ (P p.1) p.2) :
    AlgebraicIndependent K fun p : ι × ℤ ↦ s p.1 p.2 := by
  refine algebraicIndependent_iff.2 fun p hp ↦ ?_
  -- choose `N` such that all variables of `p` have indices `(i, j)` with `j ≥ -d i N`
  obtain ⟨N, hN'⟩ : ∃ N, ∀ q ∈ p.vars, (-q.2).toNat ≤ N :=
    ⟨_, fun _ hq ↦ Finset.le_sup (f := fun q : ι × ℤ ↦ (-q.2).toNat) hq⟩
  have hN : (p.vars : Set (ι × ℤ)) ⊆ Set.range
      (Subtype.val : (LaurentCoordinateAlgebra.MultiStageIndex fun i ↦ d i * N) → ι × ℤ) := by
    intro q hq
    have hqN : (-q.2).toNat ≤ d q.1 * N :=
      (hN' q hq).trans (Nat.le_mul_of_pos_left N (h.degree_pos hP q.1))
    exact ⟨⟨q, by dsimp only; omega⟩, rfl⟩
  obtain ⟨p, rfl⟩ := exists_rename_eq_of_vars_subset_range p _ Subtype.val_injective hN
  rw [aeval_rename] at hp
  have hp' : aeval (fun p : LaurentCoordinateAlgebra.MultiStageIndex fun i ↦ d i * N ↦
      s p.val.1 p.val.2) p ∈ centerOrderIdeal Φ hΦ hΦs a N := by
    convert zero_mem (centerOrderIdeal Φ hΦ hΦs a N) using 1
    exact hp
  rw [(h.aeval_mem_centerOrderIdeal_iff hP).1 hp', map_zero]

/-! ### Generation -/

/-- If the jet coordinates of the symbols generate the invariants on arcs, then every element of the
center agrees modulo each `Z ∩ ker (Û → U / I_N)` with an element of the image. -/
theorem exists_sub_centerHom_mem (h : HasJetSymbols P d s)
    (hL : ArcAlgebra.currentInvariants (SymmetricAlgebra.lieModuleDerivation K L L) ≤
      Algebra.adjoin K (Set.range fun p : ι × ℕ ↦ jetCoord K ⊤ (P p.1) p.2)) (z : Z) (N : ℕ) :
    ∃ x, z - h.centerHom x ∈ centerOrderIdeal Φ hΦ hΦs a N := by
  obtain ⟨p, hp⟩ := h.exists_sub_aeval_mem hL z N
  refine ⟨aeval (fun p : ι × ℤ ↦ LaurentCoordinateAlgebra.coord p.1 p.2) p, ?_⟩
  rw [← AlgHom.comp_apply, comp_aeval]
  simpa only [centerHom_coord] using hp

/-- If the jet coordinates of the symbols generate the invariants on arcs, then the image of the
coordinate algebra is dense in the center. -/
theorem denseRange_centerHom (h : HasJetSymbols P d s)
    (hL : ArcAlgebra.currentInvariants (SymmetricAlgebra.lieModuleDerivation K L L) ≤
      Algebra.adjoin K (Set.range fun p : ι × ℕ ↦ jetCoord K ⊤ (P p.1) p.2)) :
    DenseRange h.centerHom := by
  have hle : Algebra.adjoin K (Set.range fun p : ι × ℤ ↦ s p.1 p.2) ≤ h.centerHom.range :=
    Algebra.adjoin_le <| Set.range_subset_iff.2 fun p ↦ ⟨_, h.centerHom_coord p.1 p.2⟩
  exact (h.dense_adjoin_range_of_currentInvariants_le hL).mono hle

/-- The polynomials in the central elements `s i j` are dense in the center as soon as the image of
the coordinate algebra is. -/
theorem dense_adjoin_range (h : HasJetSymbols P d s) (hd : DenseRange h.centerHom) :
    Dense (Algebra.adjoin K (Set.range fun p : ι × ℤ ↦ s p.1 p.2) : Set Z) := by
  convert hd.dense_image h.continuous_centerHom
    LaurentCoordinateAlgebra.dense_adjoin_range_coord using 1
  rw [← Subalgebra.coe_map, AlgHom.map_adjoin, ← Set.range_comp]
  simp [Function.comp_def]

/-- **The comparison theorem.** If the jet coordinates of
the symbols are algebraically independent and generate the invariants of the formal currents on
arcs, then the homomorphism from the coordinate algebra to the center is bijective. -/
theorem centerHom_bijective (h : HasJetSymbols P d s)
    (hP : AlgebraicIndependent K fun p : ι × ℕ ↦ jetCoord K ⊤ (P p.1) p.2)
    (hL : ArcAlgebra.currentInvariants (SymmetricAlgebra.lieModuleDerivation K L L) ≤
      Algebra.adjoin K (Set.range fun p : ι × ℕ ↦ jetCoord K ⊤ (P p.1) p.2)) :
    Function.Bijective h.centerHom :=
  -- the image is closed and dense
  ⟨h.centerHom_injective hP, Set.range_eq_univ.1 <|
    (h.isClosedEmbedding_centerHom hP).isClosed_range.dense_iff.1 (h.denseRange_centerHom hL)⟩

/-! ### The isomorphism -/

section Equiv

variable (h : HasJetSymbols P d s)
  (hP : AlgebraicIndependent K fun p : ι × ℕ ↦ jetCoord K ⊤ (P p.1) p.2)
  (hs : Function.Surjective h.centerHom)

/-- **The center as a coordinate algebra.** If the jet coordinates of the symbols are algebraically
independent and the homomorphism `TauCeti.CurrentAlgebra.HasJetSymbols.centerHom` is surjective, for
example because the jet coordinates generate the invariants on arcs
(`TauCeti.CurrentAlgebra.HasJetSymbols.centerHom_bijective`), then it is an isomorphism of
topological algebras from the coordinate algebra of `ι`-tuples of Laurent series onto the center. -/
def centerEquiv : LaurentCoordinateAlgebra ι K ≃A[K] Z where
  toAlgEquiv := AlgEquiv.ofBijective _ ⟨h.centerHom_injective hP, hs⟩
  -- the underlying function of `AlgEquiv.ofBijective f _` is `f` (`AlgEquiv.coe_ofBijective`)
  continuous_toFun := h.continuous_centerHom
  continuous_invFun :=
    ((AlgEquiv.ofBijective _ ⟨h.centerHom_injective hP, hs⟩).toEquiv.toHomeomorphOfIsInducing
      (h.isClosedEmbedding_centerHom hP).isInducing).symm.continuous

@[simp]
theorem centerEquiv_apply (x : LaurentCoordinateAlgebra ι K) :
    h.centerEquiv hP hs x = h.centerHom x :=
  -- by construction, `AlgEquiv.ofBijective_apply`
  (rfl)

/-- The inverse isomorphism undoes `TauCeti.CurrentAlgebra.HasJetSymbols.centerHom`. -/
@[simp]
theorem centerEquiv_symm_centerHom (x : LaurentCoordinateAlgebra ι K) :
    (h.centerEquiv hP hs).symm (h.centerHom x) = x := by
  rw [← h.centerEquiv_apply hP hs, ContinuousAlgEquiv.symm_apply_apply]

/-- The inverse isomorphism sends the central element `s i j` to the coordinate `q_(i,j)`. -/
@[simp]
theorem centerEquiv_symm_generator (i : ι) (j : ℤ) :
    (h.centerEquiv hP hs).symm (s i j) = LaurentCoordinateAlgebra.coord i j := by
  rw [← h.centerHom_coord, centerEquiv_symm_centerHom]

/-- **The stages of the center**: the homomorphism from the center onto the polynomial ring in
variables `q_(i,j)` with `j ≥ -d i N` which sends `s i j` to `q_(i,j)` if `j ≥ -d i N`, and to zero
otherwise. Its kernel is `Z ∩ ker (Û → U / I_N)`
(`TauCeti.CurrentAlgebra.HasJetSymbols.centerStage_eq_zero_iff`), so that it identifies the image of
the center in `U / I_N` with this polynomial ring. -/
def centerStage (N : ℕ) :
    Z →ₐ[K] MvPolynomial (LaurentCoordinateAlgebra.MultiStageIndex fun i ↦ d i * N) K :=
  (LaurentCoordinateAlgebra.multiProj _).comp (h.centerEquiv hP hs).symm.toAlgEquiv.toAlgHom

@[simp]
theorem centerStage_centerHom (N : ℕ) (x : LaurentCoordinateAlgebra ι K) :
    h.centerStage hP hs N (h.centerHom x) =
      LaurentCoordinateAlgebra.multiProj (fun i ↦ d i * N) x :=
  congrArg (LaurentCoordinateAlgebra.multiProj _) (h.centerEquiv_symm_centerHom hP hs x)

/-- The stage `N` sends `s i j` to the variable with index `(i, j)` if `j ≥ -d i N`, and to zero
otherwise. -/
@[simp]
theorem centerStage_generator (N : ℕ) (i : ι) (j : ℤ) :
    h.centerStage hP hs N (s i j) =
      if hj : -((d i * N : ℕ) : ℤ) ≤ j then X ⟨(i, j), hj⟩ else 0 := by
  rw [← h.centerHom_coord, centerStage_centerHom, LaurentCoordinateAlgebra.multiProj_coord]

theorem centerStage_surjective (N : ℕ) : Function.Surjective (h.centerStage hP hs N) :=
  (LaurentCoordinateAlgebra.multiProj_surjective _).comp (h.centerEquiv hP hs).symm.surjective

/-- A central element is zero in the stage `N` exactly when it vanishes in `U / I_N`. -/
@[simp]
theorem centerStage_eq_zero_iff {N : ℕ} {z : Z} :
    h.centerStage hP hs N z = 0 ↔ z ∈ centerOrderIdeal Φ hΦ hΦs a N := by
  obtain ⟨x, rfl⟩ := hs z
  rw [centerStage_centerHom, h.centerHom_mem_centerOrderIdeal_iff hP]

/-! ### Central characters -/

section Character

variable {R : Type*} [CommRing R] [Algebra K R]

/-- **The central character `χ_q` of a tuple `q` of Laurent series** over a commutative `K`-algebra
`R`: the character of the center with `χ_q (s i j) = coeff_j (q i)`. -/
def centralCharacter (q : ι → LaurentSeries R) : Z →ₐ[K] R :=
  (LaurentCoordinateAlgebra.eval q (LaurentCoordinateAlgebra.exists_isPoleBound q)).comp
    (h.centerEquiv hP hs).symm.toAlgEquiv.toAlgHom

/-- The central character `χ_q` is the inverse of the isomorphism
`TauCeti.CurrentAlgebra.HasJetSymbols.centerEquiv` followed by evaluation at `q`. -/
theorem centralCharacter_apply (q : ι → LaurentSeries R) (z : Z) :
    h.centralCharacter hP hs q z =
      LaurentCoordinateAlgebra.eval q (LaurentCoordinateAlgebra.exists_isPoleBound q)
        ((h.centerEquiv hP hs).symm z) :=
  (rfl)

/-- On the image of the coordinate algebra, `χ_q` is evaluation at `q`. -/
@[simp]
theorem centralCharacter_centerHom (q : ι → LaurentSeries R) (x : LaurentCoordinateAlgebra ι K) :
    h.centralCharacter hP hs q (h.centerHom x) =
      LaurentCoordinateAlgebra.eval q (LaurentCoordinateAlgebra.exists_isPoleBound q) x := by
  rw [centralCharacter_apply, centerEquiv_symm_centerHom]

/-- The value of `χ_q` at `s i j` is the coefficient of `q i` in degree `j`. -/
@[simp]
theorem centralCharacter_generator (q : ι → LaurentSeries R) (i : ι) (j : ℤ) :
    h.centralCharacter hP hs q (s i j) = (q i).coeff j := by
  rw [← h.centerHom_coord, centralCharacter_centerHom, LaurentCoordinateAlgebra.eval_coord]

/-- The central character `χ_q` is continuous, for every topology on `R`. -/
theorem continuous_centralCharacter [TopologicalSpace R] (q : ι → LaurentSeries R) :
    Continuous (h.centralCharacter hP hs q) :=
  (LaurentCoordinateAlgebra.continuous_eval _).comp (h.centerEquiv hP hs).symm.continuous

/-- The central characters `χ_q` are natural in the coefficients. -/
@[simp]
theorem centralCharacter_map {S : Type*} [CommRing S] [Algebra K S] (f : R →ₐ[K] S)
    (q : ι → LaurentSeries R) :
    h.centralCharacter hP hs (fun i ↦ (q i).map f) = f.comp (h.centralCharacter hP hs q) := by
  ext z
  simp only [AlgHom.comp_apply, centralCharacter_apply]
  exact DFunLike.congr_fun (LaurentCoordinateAlgebra.eval_map _ f) _

variable (R) in
/-- **The continuous characters of the center are the tuples of Laurent series**, for a commutative
`K`-algebra `R` with the discrete topology: the tuple `q` corresponds to `χ_q`. -/
def centralCharacterEquiv [TopologicalSpace R] [DiscreteTopology R] :
    (ι → LaurentSeries R) ≃ {χ : Z →ₐ[K] R // Continuous χ} :=
  LaurentCoordinateAlgebra.continuousCharacterEquivOfEquiv (h.centerEquiv hP hs) R

@[simp]
theorem coe_centralCharacterEquiv_apply [TopologicalSpace R] [DiscreteTopology R]
    (q : ι → LaurentSeries R) :
    (h.centralCharacterEquiv hP hs R q).val = h.centralCharacter hP hs q :=
  LaurentCoordinateAlgebra.coe_continuousCharacterEquivOfEquiv_apply _ q

/-- The tuple attached to a continuous character `χ` has the coefficients `χ (s i j)`. -/
@[simp]
theorem coeff_centralCharacterEquiv_symm_apply [TopologicalSpace R] [DiscreteTopology R]
    (χ : {χ : Z →ₐ[K] R // Continuous χ}) (i : ι) (j : ℤ) :
    ((h.centralCharacterEquiv hP hs R).symm χ i).coeff j = χ.val (s i j) := by
  rw [centralCharacterEquiv,
    LaurentCoordinateAlgebra.coeff_continuousCharacterEquivOfEquiv_symm_apply, centerEquiv_apply,
    centerHom_coord]

end Character

end Equiv

end HasJetSymbols

end TauCeti.CurrentAlgebra
