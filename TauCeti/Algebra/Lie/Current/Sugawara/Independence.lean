/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.Sugawara.Basic
public import TauCeti.RingTheory.LaurentSeries.CoordinateAlgebra.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.Topology.UniformSpace.CompleteSeparated
import TauCeti.Algebra.Lie.Current.Sugawara.Symbol
import TauCeti.Algebra.Lie.Killing.ArcCasimir
import TauCeti.Algebra.Lie.UniversalEnveloping.Induced.Symbol

/-!
# Independence of the Segal--Sugawara modes

Let `L` be a finite-dimensional Lie algebra over a field `K` with nondegenerate Killing form `κ_L`,
let `Û = lim_N U / I_N` be the completed enveloping algebra of the residue central extension of an
invariant symmetric form `Φ` on `L` at the central value `a`, and let `Sₙ ∈ Û` be the
Segal--Sugawara modes (`TauCeti.CurrentAlgebra.sugawaraMode`).

**The vanishing threshold.** If `2 ≠ 0` in `K` and `L` is nontrivial, then `Sₙ` vanishes in
`U / I_N` exactly when `n ≥ 2 N - 1`, at every level
(`TauCeti.CurrentAlgebra.sugawaraMode_mem_completedOrderLeftIdeal_iff`). In particular every `Sₙ`
is nonzero.

**The critical level.** If `2 a Φ = κ_L`, then the modes `Sₙ` are central. Since they tend to zero
as `n → ∞`, there is a continuous homomorphism

`lim_N K[q_j : j ≥ -N] → Z(Û)`, `q_j ↦ S_{-j-2}`,

from the coordinate algebra of the space of Laurent series `q = ∑ⱼ q_j tʲ` to the center of `Û`
(`TauCeti.CurrentAlgebra.sugawaraCenterHom`). Let `L` be nontrivial. Then the image of `x` vanishes
in `U / I_N` exactly when the projection of `x` to the polynomial ring `K[q_j : j ≥ -2 N]` is zero
(`TauCeti.CurrentAlgebra.sugawaraCenterHom_mem_centerOrderIdeal_iff`), so the homomorphism is
injective and a homeomorphism onto a closed subalgebra
(`TauCeti.CurrentAlgebra.isClosedEmbedding_sugawaraCenterHom`). In other words the Segal--Sugawara
modes are topologically free generators of a closed subalgebra of the critical center; in
particular they are algebraically independent
(`TauCeti.CurrentAlgebra.algebraicIndependent_sugawaraMode`). For `L = 𝔰𝔩₂` in characteristic zero
the theorem of Feigin and Frenkel says that this subalgebra is the whole center; up to
the normalisation of `Sₙ` by a nonzero scalar, the coordinate algebra is then the algebra of
functions on the projective connections `∂_t² - q(t)` on the punctured disc. This is proved in
`TauCeti.Algebra.Lie.Current.Sugawara.FeiginFrenkel`; for simple `L` of higher rank surjectivity
fails, since the center has further generators.

**Method.** The module `U / I_N` is induced from a character of the subalgebra of the currents of
order at least `N` and the central line, so its associated graded is the symmetric algebra of the
quotient `L((t)) / tᴺ L[[t]]`, which is the arc algebra of `S(L)`. The symbol of `Sₙ` there is the
jet coordinate of order `2 N - 2 - n` of the quadratic Casimir element of `S(L)`
(`TauCeti.CurrentAlgebra.exists_symbol_sugawaraMode_eq_jetCoord`), and these jet coordinates are
algebraically independent (`TauCeti.algebraicIndependent_jetCoord_symmetricCasimir`).

## Main definitions

* `TauCeti.CurrentAlgebra.sugawaraCenterHom`: the homomorphism `q_j ↦ S_{-j-2}` from the coordinate
  algebra of Laurent series to the center at the critical level.
* `TauCeti.CurrentAlgebra.sugawaraCenterEquiv`: the same map as an isomorphism of topological
  algebras, if the modes topologically generate the center.

## Main results

* `TauCeti.CurrentAlgebra.sugawaraMode_mem_completedOrderLeftIdeal_iff`: `Sₙ` vanishes in `U / I_N`
  exactly when `n ≥ 2 N - 1`.
* `TauCeti.CurrentAlgebra.sugawaraMode_ne_zero`: every `Sₙ` is nonzero.
* `TauCeti.CurrentAlgebra.sugawaraCenterHom_mem_centerOrderIdeal_iff`,
  `TauCeti.CurrentAlgebra.isClosedEmbedding_sugawaraCenterHom`: the homomorphism from the coordinate
  algebra is a closed embedding, and matches the two filtrations.
* `TauCeti.CurrentAlgebra.algebraicIndependent_sugawaraMode`: at the critical level the modes `Sₙ`
  are algebraically independent.
* `TauCeti.CurrentAlgebra.dense_adjoin_range_sugawaraMode`: if the homomorphism is surjective, the
  polynomials in the modes `Sₙ` are dense in the center.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, §3.2 for the Segal--Sugawara modes and
  §4.3.2, in particular Lemma 4.3.5 and Proposition 4.3.4, for the description of the center of the
  completed enveloping algebra at the critical level as a completed polynomial algebra.
-/

public section

noncomputable section

open LieAlgebra TauCeti.UniversalEnvelopingAlgebra MvPolynomial
open LieAlgebra.ofTwoCocycle (centralElement envelopingι envelopingι_apply)

namespace TauCeti.CurrentAlgebra

/-! ### The vanishing threshold -/

section Threshold

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  [LieAlgebra.IsKilling K L]
  {Φ : LinearMap.BilinForm K L} {hΦ : Φ.lieInvariant L} {hΦs : Φ.IsSymm} {a : K}

/-- For `n ≥ 2 N - 1` the Segal--Sugawara mode `Sₙ` vanishes in `U / I_N`, at every level and
central value. -/
theorem sugawaraMode_mem_completedOrderLeftIdeal {n : ℤ} {N : ℕ} (h : 2 * (N : ℤ) - 1 ≤ n) :
    sugawaraMode Φ hΦ hΦs a n ∈ completedOrderLeftIdeal Φ hΦ hΦs a N := by
  rw [sugawaraMode_eq_sum (Module.finBasis K L)]
  exact Submodule.sum_mem _ fun _ _ ↦ normalOrderedMode_mem_completedOrderLeftIdeal h _ _

local notation "E" => LieAlgebra.ofTwoCocycle (twoCocycleOfBilinear K L Φ hΦ hΦs)

/-- **The symbols of the Segal--Sugawara modes are independent.** Modulo the currents of order at
least `N`, the modes `Sₙ` with `n ≤ 2 N - 2` have representatives of filtration degree two with
algebraically independent symbols. -/
private theorem exists_algebraicIndependent_symbol [NeZero (2 : K)] [Nontrivial L] (N : ℕ) :
    ∃ w : {n : ℤ // n ≤ 2 * N - 2} → pbwFiltration K E 2,
      (∀ n : {n : ℤ // n ≤ 2 * N - 2}, sugawaraMode Φ hΦ hΦs a n - toCompletedEnveloping Φ hΦ hΦs a
        (CentralQuotient.mk (centralElement _) a (w n)) ∈ completedOrderLeftIdeal Φ hΦ hΦs a N) ∧
      AlgebraicIndependent K fun n ↦ SymmetricAlgebra.map K
        (orderExtensionLieSubalgebra Φ hΦ hΦs N).toSubmodule.mkQ (pbwSymbol K E 2 (w n)) := by
  choose w hw hsymb using fun n : {n : ℤ // n ≤ 2 * N - 2} ↦
    exists_symbol_sugawaraMode_eq_jetCoord Φ hΦ hΦs a n.property
  refine ⟨w, hw, .of_comp (orderExtensionArcEquiv Φ hΦ hΦs N).toAlgHom ?_⟩
  have hinj : Function.Injective fun n : {n : ℤ // n ≤ 2 * N - 2} ↦
      (2 * (N : ℤ) - 2 - n).toNat := fun m n h ↦ Subtype.ext <| by
    have := m.property
    have := n.property
    simp only at h
    omega
  convert (algebraicIndependent_jetCoord_symmetricCasimir K L).comp _ hinj using 1
  exact funext hsymb

variable [NeZero (2 : K)] [Nontrivial L]

/-- **The Segal--Sugawara modes which vanish in `U / I_N`.** Away from characteristic two, for
nontrivial `L`, the mode `Sₙ` lies in the kernel of `Û → U / I_N` exactly when `n ≥ 2 N - 1`, at
every level and central value. -/
theorem sugawaraMode_mem_completedOrderLeftIdeal_iff {n : ℤ} {N : ℕ} :
    sugawaraMode Φ hΦ hΦs a n ∈ completedOrderLeftIdeal Φ hΦ hΦs a N ↔ 2 * (N : ℤ) - 1 ≤ n := by
  refine ⟨fun hS ↦ not_lt.1 fun hn ↦ ?_, sugawaraMode_mem_completedOrderLeftIdeal⟩
  -- otherwise the symbol of a representative of `Sₙ` would vanish
  obtain ⟨w, hw, hind⟩ := exists_algebraicIndependent_symbol (Φ := Φ) (hΦ := hΦ) (hΦs := hΦs)
    (a := a) N
  have hu := sub_mem hS (hw ⟨n, by omega⟩)
  rw [sub_sub_cancel] at hu
  replace hu := toCompletedEnveloping_mk_mem_completedOrderLeftIdeal_iff.1 hu
  exact hind.ne_zero ⟨n, by omega⟩
    ((LieCharacter.map_mkQ_pbwSymbol_eq_zero_iff _ _).2 (Submodule.mem_sup_left hu))

/-- **Every Segal--Sugawara mode is nonzero** in `Û` away from characteristic two, for nontrivial
`L`, at every level and central value. -/
theorem sugawaraMode_ne_zero (n : ℤ) : sugawaraMode Φ hΦ hΦs a n ≠ 0 := fun h0 ↦ by
  have h : 2 * ((-n).toNat + n.toNat + 1 : ℕ) - 1 ≤ n :=
    sugawaraMode_mem_completedOrderLeftIdeal_iff (Φ := Φ) (hΦ := hΦ) (hΦs := hΦs) (a := a).1
      (h0 ▸ zero_mem _)
  omega

end Threshold

/-! ### The critical level -/

section Critical

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  [LieAlgebra.IsKilling K L]
  {Φ : LinearMap.BilinForm K L} {hΦ : Φ.lieInvariant L} {hΦs : Φ.IsSymm} {a : K}

local notation "Û" => CompletedEnveloping Φ hΦ hΦs a
local notation "Z" => Subalgebra.center K Û

/-- At the critical level the modes `S_{-j-2}` tend to zero in the center as `j → -∞`. -/
private theorem exists_sugawaraMode_mem_of_mem_nhds (h : (2 * a) • Φ = killingForm K L)
    (V : Set Z) (hV : V ∈ nhds 0) : ∃ N : ℕ, ∀ _ : Unit, ∀ j < -(N : ℤ),
      (⟨sugawaraMode Φ hΦ hΦs a (-j - 2), sugawaraMode_mem_center h _⟩ : Z) ∈ V := by
  obtain ⟨N, -, hN⟩ := (hasBasis_nhds_zero_center Φ hΦ hΦs a).mem_iff.1 hV
  refine ⟨2 * N, fun _ j hj ↦ hN (mem_centerOrderIdeal_iff_coe_mem.2 ?_)⟩
  push_cast at hj
  exact sugawaraMode_mem_completedOrderLeftIdeal (by omega)

/-- **The homomorphism to the critical center defined by the Segal--Sugawara modes.** At the
critical level `2 a Φ = κ_L`, the continuous homomorphism from the coordinate algebra
`lim_N K[q_j : j ≥ -N]` of the Laurent series `q = ∑ⱼ q_j tʲ` to the center of `Û` sending the
coordinate `q_j` to the mode `S_{-j-2}`. In other words, the series `∑ₙ Sₙ t^(-n-2)` is the generic
Laurent series. -/
def sugawaraCenterHom (h : (2 * a) • Φ = killingForm K L) :
    LaurentCoordinateAlgebra Unit K →ₐ[K] Z :=
  LaurentCoordinateAlgebra.lift
    (fun _ j ↦ ⟨sugawaraMode Φ hΦ hΦs a (-j - 2), sugawaraMode_mem_center h _⟩)
    (exists_sugawaraMode_mem_of_mem_nhds h)

variable (h : (2 * a) • Φ = killingForm K L)

/-- The coordinate `q_j` goes to the Segal--Sugawara mode `S_{-j-2}`. -/
theorem coe_sugawaraCenterHom_coord (j : ℤ) :
    (sugawaraCenterHom (hΦ := hΦ) (hΦs := hΦs) h (LaurentCoordinateAlgebra.coord () j) : Û) =
      sugawaraMode Φ hΦ hΦs a (-j - 2) :=
  congrArg Subtype.val (LaurentCoordinateAlgebra.lift_coord _ () j)

/-- The homomorphism to the critical center is continuous. -/
theorem continuous_sugawaraCenterHom :
    Continuous (sugawaraCenterHom (hΦ := hΦ) (hΦs := hΦs) h) :=
  LaurentCoordinateAlgebra.continuous_lift _

variable {h} in
/-- If the homomorphism `TauCeti.CurrentAlgebra.sugawaraCenterHom` is surjective, then the
polynomials in the Segal--Sugawara modes are dense in the critical center. -/
theorem dense_adjoin_range_sugawaraMode
    (hs : Function.Surjective (sugawaraCenterHom (hΦ := hΦ) (hΦs := hΦs) h)) :
    Dense (Algebra.adjoin K (Set.range fun n : ℤ ↦
      (⟨sugawaraMode Φ hΦ hΦs a n, sugawaraMode_mem_center h n⟩ : Z)) : Set Z) := by
  refine (hs.denseRange.dense_image (continuous_sugawaraCenterHom h)
    LaurentCoordinateAlgebra.dense_adjoin_range_coord).mono ?_
  rw [← Subalgebra.coe_map, AlgHom.map_adjoin]
  refine Algebra.adjoin_mono ?_
  rintro _ ⟨_, ⟨⟨⟨⟩, j⟩, rfl⟩, rfl⟩
  exact ⟨-j - 2, Subtype.ext (coe_sugawaraCenterHom_coord h j).symm⟩

variable [Nontrivial L]

/-- No nonzero polynomial in distinct modes `Sₙ` with `n ≤ 2 N - 2` vanishes in `U / I_N`. -/
private theorem aeval_sugawaraMode_mem_iff {σ : Type*} {n : σ → ℤ} (hn : Function.Injective n)
    {N : ℕ} (hnN : ∀ i, n i ≤ 2 * N - 2) {p : MvPolynomial σ K} :
    aeval (fun i ↦ (⟨sugawaraMode Φ hΦ hΦs a (n i), sugawaraMode_mem_center h _⟩ : Z)) p ∈
        centerOrderIdeal Φ hΦ hΦs a N ↔ p = 0 := by
  have := neZero_two_of_smul_eq_killingForm h
  rw [mem_centerOrderIdeal_iff_coe_mem]
  obtain ⟨w, hw, hind⟩ := exists_algebraicIndependent_symbol (Φ := Φ) (hΦ := hΦ) (hΦs := hΦs)
    (a := a) N
  exact LieCharacter.aeval_mem_iff_eq_zero_of_algebraicIndependent (orderCharacter Φ hΦ hΦs a N)
    (f := (toCompletedEnveloping Φ hΦ hΦs a).comp (CentralQuotient.mk (centralElement _) a))
    (I := completedOrderLeftIdeal Φ hΦ hΦs a N)
    (fun _ ↦ toCompletedEnveloping_mk_mem_completedOrderLeftIdeal_iff.1) _ (fun _ ↦ 2)
    (fun i ↦ w ⟨n i, hnN i⟩) (fun i ↦ hw ⟨n i, hnN i⟩)
    (hind.comp (fun i ↦ ⟨n i, hnN i⟩) fun i j hij ↦ hn (Subtype.mk.inj hij))

/-- **The filtration of the critical center on the Segal--Sugawara generators.** The image of `x`
in the center vanishes in `U / I_N` exactly when the projection of `x` to the polynomial ring
`K[q_j : j ≥ -2 N]` is zero. -/
theorem sugawaraCenterHom_mem_centerOrderIdeal_iff {N : ℕ} {x : LaurentCoordinateAlgebra Unit K} :
    sugawaraCenterHom (hΦ := hΦ) (hΦs := hΦs) h x ∈ centerOrderIdeal Φ hΦ hΦs a N ↔
      LaurentCoordinateAlgebra.proj (2 * N) x = 0 := by
  have hclosed : IsClosed (centerOrderIdeal Φ hΦ hΦs a N : Set Z) := by
    convert (isClosed_completedOrderLeftIdeal Φ hΦ hΦs a N).preimage continuous_subtypeVal using 1
    exact Set.ext fun z ↦ mem_centerOrderIdeal_iff_coe_mem
  -- modulo the closed ideal, the homomorphism is a substitution in the stage `2 N`
  have hsub := LaurentCoordinateAlgebra.lift_sub_aeval_proj_mem
    (exists_sugawaraMode_mem_of_mem_nhds (hΦ := hΦ) (hΦs := hΦs) h) hclosed (N := 2 * N)
    (fun _ j hj ↦ mem_centerOrderIdeal_iff_coe_mem.2
      (sugawaraMode_mem_completedOrderLeftIdeal (by push_cast at hj; omega))) x
  have hlift : sugawaraCenterHom (hΦ := hΦ) (hΦs := hΦs) h x ∈ centerOrderIdeal Φ hΦ hΦs a N ↔ _ :=
    ⟨fun hx ↦ (Submodule.sub_mem_iff_right _ hx).1 hsub,
      fun hx ↦ (Submodule.sub_mem_iff_left _ hx).1 hsub⟩
  refine hlift.trans (aeval_sugawaraMode_mem_iff h
    (n := fun i : LaurentCoordinateAlgebra.StageIndex Unit (2 * N) ↦ -i.val.2 - 2)
    (fun i j hij ↦ Subtype.ext (Prod.ext rfl ?_)) fun i ↦ ?_)
  · dsimp only at hij
    omega
  · have := i.property
    push_cast at this
    omega

/-- The homomorphism from the coordinate algebra to the critical center is injective. -/
theorem sugawaraCenterHom_injective :
    Function.Injective (sugawaraCenterHom (hΦ := hΦ) (hΦs := hΦs) h) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ LaurentCoordinateAlgebra.ext fun N ↦ ?_
  rw [map_zero]
  exact LaurentCoordinateAlgebra.proj_eq_zero_of_le (Nat.le_mul_of_pos_left N two_pos)
    ((sugawaraCenterHom_mem_centerOrderIdeal_iff h).1 (hx ▸ zero_mem _))

/-- **The Segal--Sugawara modes are topologically free generators of a closed subalgebra of the
critical center.** The homomorphism from the coordinate algebra of Laurent series is a
homeomorphism onto its image, which is closed. -/
theorem isClosedEmbedding_sugawaraCenterHom :
    Topology.IsClosedEmbedding (sugawaraCenterHom (hΦ := hΦ) (hΦs := hΦs) h) := by
  have hind : Topology.IsInducing (sugawaraCenterHom (hΦ := hΦ) (hΦs := hΦs) h) := by
    refine IsTopologicalAddGroup.isInducing_iff_nhds_zero.2 (le_antisymm ?_ ?_)
    · simpa using ((continuous_sugawaraCenterHom (hΦ := hΦ) (hΦs := hΦs) h).tendsto 0).le_comap
    · refine (((hasBasis_nhds_zero_center Φ hΦ hΦs a).comap _).le_basis_iff
        LaurentCoordinateAlgebra.hasBasis_nhds_zero).2 fun N _ ↦ ⟨N, trivial, fun x hx ↦ ?_⟩
      exact LaurentCoordinateAlgebra.proj_eq_zero_of_le (Nat.le_mul_of_pos_left N two_pos)
        ((sugawaraCenterHom_mem_centerOrderIdeal_iff h).1 hx)
  -- the additive group of `Z` is here that of the subalgebra; the instance in
  -- `TauCeti.Topology.Algebra.Algebra.Center` is for the commutative ring structure of the center,
  -- which is not reducibly equal to it
  have : IsUniformAddGroup Z := (Z).toSubring.toAddSubgroup.isUniformAddGroup
  exact ⟨⟨hind, sugawaraCenterHom_injective h⟩,
    (AddMonoidHom.isUniformInducing_of_isInducing hind).isComplete_range.isClosed⟩

section Equiv

variable (hs : Function.Surjective (sugawaraCenterHom (hΦ := hΦ) (hΦs := hΦs) h))

/-- If the Segal--Sugawara modes topologically generate the critical center, then the homomorphism
`TauCeti.CurrentAlgebra.sugawaraCenterHom`, `q_j ↦ S_{-j-2}`, is an isomorphism of topological
algebras from the coordinate algebra of Laurent series onto the center. -/
def sugawaraCenterEquiv : LaurentCoordinateAlgebra Unit K ≃A[K] Z where
  toAlgEquiv := AlgEquiv.ofBijective _ ⟨sugawaraCenterHom_injective h, hs⟩
  -- the underlying function of `AlgEquiv.ofBijective f _` is `f` (`AlgEquiv.coe_ofBijective`)
  continuous_toFun := continuous_sugawaraCenterHom h
  continuous_invFun :=
    ((AlgEquiv.ofBijective _ ⟨sugawaraCenterHom_injective h, hs⟩).toEquiv.toHomeomorphOfIsInducing
      (isClosedEmbedding_sugawaraCenterHom h).isInducing).symm.continuous

@[simp]
theorem sugawaraCenterEquiv_apply (x : LaurentCoordinateAlgebra Unit K) :
    sugawaraCenterEquiv h hs x = sugawaraCenterHom h x :=
  -- by construction, `AlgEquiv.ofBijective_apply`
  (rfl)

/-- The inverse isomorphism undoes `TauCeti.CurrentAlgebra.sugawaraCenterHom`. -/
@[simp]
theorem sugawaraCenterEquiv_symm_sugawaraCenterHom (x : LaurentCoordinateAlgebra Unit K) :
    (sugawaraCenterEquiv h hs).symm (sugawaraCenterHom h x) = x := by
  rw [← sugawaraCenterEquiv_apply h hs, ContinuousAlgEquiv.symm_apply_apply]

/-- The inverse isomorphism sends the Segal--Sugawara mode `Sₙ` to the coordinate `q_{-n-2}`. -/
@[simp]
theorem sugawaraCenterEquiv_symm_sugawaraMode (n : ℤ) :
    (sugawaraCenterEquiv h hs).symm ⟨sugawaraMode Φ hΦ hΦs a n, sugawaraMode_mem_center h n⟩ =
      LaurentCoordinateAlgebra.coord () (-n - 2) := by
  rw [ContinuousAlgEquiv.symm_apply_eq, sugawaraCenterEquiv_apply]
  exact Subtype.ext (by rw [coe_sugawaraCenterHom_coord, show -(-n - 2) - 2 = n by ring])

end Equiv

/-- **The Segal--Sugawara modes are algebraically independent at the critical level.** -/
theorem algebraicIndependent_sugawaraMode :
    AlgebraicIndependent K fun n : ℤ ↦
      (⟨sugawaraMode Φ hΦ hΦs a n, sugawaraMode_mem_center h n⟩ : Z) := by
  convert ((LaurentCoordinateAlgebra.algebraicIndependent_coord Unit K).map'
    (sugawaraCenterHom_injective (hΦ := hΦ) (hΦs := hΦs) h)).comp (fun n : ℤ ↦ ((), -n - 2))
    (fun m n hmn ↦ by have := congrArg Prod.snd hmn; dsimp only at this; omega) using 1
  exact funext fun n ↦ Subtype.ext (by simp [coe_sugawaraCenterHom_coord])

end Critical

end TauCeti.CurrentAlgebra
