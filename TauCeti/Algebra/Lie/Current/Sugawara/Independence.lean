/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.JetSymbol.Basic
public import TauCeti.Algebra.Lie.Current.Sugawara.Basic
public import TauCeti.Algebra.Lie.Killing.SymmetricAlgebra
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import TauCeti.Algebra.Lie.Current.JetSymbol.Vacuum
import TauCeti.Algebra.Lie.Current.Sugawara.Symbol
import TauCeti.Algebra.Lie.Current.Sugawara.Vacuum.Field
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
algebraically independent (`TauCeti.algebraicIndependent_jetCoord_symmetricCasimir`). At the
critical level this says that the series `∑ⱼ S_{-j-2} tʲ` has the quadratic Casimir as jet symbol
(`TauCeti.CurrentAlgebra.hasJetSymbols_sugawaraMode`), and the statements about the center are the
case of one series in `TauCeti.Algebra.Lie.Current.JetSymbol.Basic`.

## Main definitions

* `TauCeti.CurrentAlgebra.sugawaraCenterHom`: the homomorphism `q_j ↦ S_{-j-2}` from the coordinate
  algebra of Laurent series to the center at the critical level.
* `TauCeti.CurrentAlgebra.sugawaraCenterEquiv`: the same map as an isomorphism of topological
  algebras, if the modes topologically generate the center.

## Main results

* `TauCeti.CurrentAlgebra.sugawaraMode_mem_completedOrderLeftIdeal_iff`: `Sₙ` vanishes in `U / I_N`
  exactly when `n ≥ 2 N - 1`.
* `TauCeti.CurrentAlgebra.sugawaraMode_ne_zero`: every `Sₙ` is nonzero.
* `TauCeti.CurrentAlgebra.hasJetSymbols_sugawaraMode`: at the critical level the series of modes has
  the quadratic Casimir as jet symbol in degree two.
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

variable [NeZero (2 : K)] [Nontrivial L]

/-- **The Segal--Sugawara modes which vanish in `U / I_N`.** Away from characteristic two, for
nontrivial `L`, the mode `Sₙ` lies in the kernel of `Û → U / I_N` exactly when `n ≥ 2 N - 1`, at
every level and central value. -/
theorem sugawaraMode_mem_completedOrderLeftIdeal_iff {n : ℤ} {N : ℕ} :
    sugawaraMode Φ hΦ hΦs a n ∈ completedOrderLeftIdeal Φ hΦ hΦs a N ↔ 2 * (N : ℤ) - 1 ≤ n := by
  refine ⟨fun hS ↦ not_lt.1 fun hn ↦ ?_, sugawaraMode_mem_completedOrderLeftIdeal⟩
  -- otherwise the symbol of a representative of `Sₙ`, a jet coordinate of the Casimir, would vanish
  obtain ⟨w, hw, hsymb⟩ := exists_symbol_sugawaraMode_eq_jetCoord Φ hΦ hΦs a (n := n) (N := N)
    (by omega)
  have hu := sub_mem hS hw
  rw [sub_sub_cancel] at hu
  replace hu := toCompletedEnveloping_mk_mem_completedOrderLeftIdeal_iff.1 hu
  rw [(LieCharacter.map_mkQ_pbwSymbol_eq_zero_iff _ _).2 (Submodule.mem_sup_left hu),
    map_zero] at hsymb
  exact (algebraicIndependent_jetCoord_symmetricCasimir K L).ne_zero _ hsymb.symm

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

/-- **The series of critical Segal--Sugawara modes has the quadratic Casimir as jet symbol.** At the
critical level the series `∑ⱼ S_{-j-2} tʲ` of central elements has the jet symbol `Ω` in degree two,
for the quadratic Casimir element `Ω` of `S(L)`. -/
theorem hasJetSymbols_sugawaraMode (h : (2 * a) • Φ = killingForm K L) :
    HasJetSymbols (fun _ : Unit ↦ symmetricCasimir K L) (fun _ ↦ 2)
      fun _ j ↦ (⟨sugawaraMode Φ hΦ hΦs a (-j - 2), sugawaraMode_mem_center h _⟩ : Z) := by
  -- `Sₙ` is the mode of index `n + 1` of the Segal--Sugawara vector
  have hS (n : ℤ) : vacuumMode n (sugawaraVacuum Φ hΦ hΦs a) = sugawaraMode Φ hΦ hΦs a (n - 1) := by
    rw [← vacuumMode_sugawaraVacuum, sub_add_cancel]
  convert hasJetSymbols_vacuumMode (v := fun _ : Unit ↦ sugawaraVacuum Φ hΦ hΦs a)
    (fun _ n ↦ hS n ▸ sugawaraMode_mem_center h (n - 1))
    (fun _ ↦ sugawaraVacuum_mem_vacuumDegreePiece Φ hΦ hΦs a)
    (fun _ ↦ hasVacuumSymbol_sugawaraVacuum Φ hΦ hΦs a) using 4 with _ j
  rw [hS]
  congr 1
  ring

/-- **The homomorphism to the critical center defined by the Segal--Sugawara modes.** At the
critical level `2 a Φ = κ_L`, the continuous homomorphism from the coordinate algebra
`lim_N K[q_j : j ≥ -N]` of the Laurent series `q = ∑ⱼ q_j tʲ` to the center of `Û` sending the
coordinate `q_j` to the mode `S_{-j-2}`. In other words, the series `∑ₙ Sₙ t^(-n-2)` is the generic
Laurent series. -/
def sugawaraCenterHom (h : (2 * a) • Φ = killingForm K L) :
    LaurentCoordinateAlgebra Unit K →ₐ[K] Z :=
  (hasJetSymbols_sugawaraMode h).centerHom

variable (h : (2 * a) • Φ = killingForm K L)

/-- The homomorphism to the critical center is the one attached to the jet symbol of the series of
Segal--Sugawara modes. -/
theorem sugawaraCenterHom_def : sugawaraCenterHom (hΦ := hΦ) (hΦs := hΦs) h =
    (hasJetSymbols_sugawaraMode h).centerHom :=
  (rfl)

/-- The coordinate `q_j` goes to the Segal--Sugawara mode `S_{-j-2}`. -/
theorem coe_sugawaraCenterHom_coord (j : ℤ) :
    (sugawaraCenterHom (hΦ := hΦ) (hΦs := hΦs) h (LaurentCoordinateAlgebra.coord () j) : Û) =
      sugawaraMode Φ hΦ hΦs a (-j - 2) :=
  congrArg Subtype.val ((hasJetSymbols_sugawaraMode h).centerHom_coord () j)

/-- The homomorphism to the critical center is continuous. -/
theorem continuous_sugawaraCenterHom :
    Continuous (sugawaraCenterHom (hΦ := hΦ) (hΦs := hΦs) h) :=
  (hasJetSymbols_sugawaraMode h).continuous_centerHom

variable {h} in
/-- If the homomorphism `TauCeti.CurrentAlgebra.sugawaraCenterHom` is surjective, then the
polynomials in the Segal--Sugawara modes are dense in the critical center. -/
theorem dense_adjoin_range_sugawaraMode
    (hs : Function.Surjective (sugawaraCenterHom (hΦ := hΦ) (hΦs := hΦs) h)) :
    Dense (Algebra.adjoin K (Set.range fun n : ℤ ↦
      (⟨sugawaraMode Φ hΦ hΦs a n, sugawaraMode_mem_center h n⟩ : Z)) : Set Z) := by
  refine ((hasJetSymbols_sugawaraMode h).dense_adjoin_range hs.denseRange).mono
    (Algebra.adjoin_mono ?_)
  rintro _ ⟨⟨_, j⟩, rfl⟩
  exact ⟨-j - 2, rfl⟩

variable [Nontrivial L]

include h in
/-- The jet coordinates of the quadratic Casimir element are independent, as a family indexed by
`Unit × ℕ`. -/
private theorem algebraicIndependent_jetCoord_unit : AlgebraicIndependent K
    fun p : Unit × ℕ ↦ jetCoord K ⊤ (symmetricCasimir K L) p.2 :=
  have := neZero_two_of_smul_eq_killingForm h
  (algebraicIndependent_jetCoord_symmetricCasimir K L).comp Prod.snd Prod.snd_injective

/-- **The filtration of the critical center on the Segal--Sugawara generators.** The image of `x`
in the center vanishes in `U / I_N` exactly when the projection of `x` to the polynomial ring
`K[q_j : j ≥ -2 N]` is zero. -/
theorem sugawaraCenterHom_mem_centerOrderIdeal_iff {N : ℕ} {x : LaurentCoordinateAlgebra Unit K} :
    sugawaraCenterHom (hΦ := hΦ) (hΦs := hΦs) h x ∈ centerOrderIdeal Φ hΦ hΦs a N ↔
      LaurentCoordinateAlgebra.proj (2 * N) x = 0 := by
  rw [← LaurentCoordinateAlgebra.multiProj_const, sugawaraCenterHom_def]
  exact (hasJetSymbols_sugawaraMode h).centerHom_mem_centerOrderIdeal_iff
    (algebraicIndependent_jetCoord_unit h)

/-- The homomorphism from the coordinate algebra to the critical center is injective. -/
theorem sugawaraCenterHom_injective :
    Function.Injective (sugawaraCenterHom (hΦ := hΦ) (hΦs := hΦs) h) :=
  (hasJetSymbols_sugawaraMode h).centerHom_injective (algebraicIndependent_jetCoord_unit h)

/-- **The Segal--Sugawara modes are topologically free generators of a closed subalgebra of the
critical center.** The homomorphism from the coordinate algebra of Laurent series is a
homeomorphism onto its image, which is closed. -/
theorem isClosedEmbedding_sugawaraCenterHom :
    Topology.IsClosedEmbedding (sugawaraCenterHom (hΦ := hΦ) (hΦs := hΦs) h) :=
  (hasJetSymbols_sugawaraMode h).isClosedEmbedding_centerHom (algebraicIndependent_jetCoord_unit h)

section Equiv

variable (hs : Function.Surjective (sugawaraCenterHom (hΦ := hΦ) (hΦs := hΦs) h))

/-- If the Segal--Sugawara modes topologically generate the critical center, then the homomorphism
`TauCeti.CurrentAlgebra.sugawaraCenterHom`, `q_j ↦ S_{-j-2}`, is an isomorphism of topological
algebras from the coordinate algebra of Laurent series onto the center. -/
def sugawaraCenterEquiv : LaurentCoordinateAlgebra Unit K ≃A[K] Z :=
  (hasJetSymbols_sugawaraMode h).centerEquiv (algebraicIndependent_jetCoord_unit h) hs

@[simp]
theorem sugawaraCenterEquiv_apply (x : LaurentCoordinateAlgebra Unit K) :
    sugawaraCenterEquiv h hs x = sugawaraCenterHom h x :=
  (hasJetSymbols_sugawaraMode h).centerEquiv_apply (algebraicIndependent_jetCoord_unit h) hs x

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
  convert ((hasJetSymbols_sugawaraMode (hΦ := hΦ) (hΦs := hΦs) h).algebraicIndependent
    (algebraicIndependent_jetCoord_unit h)).comp (fun n : ℤ ↦ ((), -n - 2))
    (fun m n hmn ↦ by have := congrArg Prod.snd hmn; dsimp only at this; omega) using 1
  -- the two sides are the modes with indices `n` and `-(-n - 2) - 2`
  exact funext fun n ↦ Subtype.ext (congrArg (sugawaraMode Φ hΦ hΦs a) (by dsimp only; omega))

end Critical

end TauCeti.CurrentAlgebra
