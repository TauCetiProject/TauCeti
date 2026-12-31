/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.Torus.TypeD
import TauCeti.Algebra.CharP.Two
import TauCeti.Data.Fin.Basic

/-!
# The surgery exact triangle of the solid-torus type `D` structures

The surgery exact triangle of Heegaard Floer homology relates the three-manifolds obtained by
filling a torus boundary along three slopes with pairwise intersection number one. In bordered
Floer homology Lipshitz, Ozsváth and Thurston deduce it from a statement about three type `D`
structures over the torus algebra, those of solid tori with framings `∞`, `-1` and `0`: the third
is homotopy equivalent to the mapping cone of a homomorphism from the first to the second. Pairing
with the type `A` module of the complement of a knot then turns the mapping cone of type `D`
structures into a mapping cone of chain complexes, whose long exact sequence is the exact
triangle. This file proves the statement about type `D` structures, over any ring `R` of
characteristic two.

The torus algebra and its chords `ρ₁, ρ₂, ρ₃, ρ₁₂, ρ₂₃, ρ₁₂₃` and idempotents `ι₀, ι₁` are those of
`TauCeti.LowDimTopology.Bordered.Torus.TypeD`; an arrow `x → y` labelled `a` means that `a ⊗ y` is
a term of `δ¹ x`. The three structures are

* `N_∞ = TauCeti.StrandsAlgebra.torusRho₂₃TypeD`, one generator `y` at `ι₁` with `y → y` labelled
  `ρ₂₃`;
* `N_{-1} = TauCeti.StrandsAlgebra.torusChainTypeD 0`, generators `x` at `ι₀` and `γ` at `ι₁` with
  `x → γ` labelled `ρ₁ + ρ₃`;
* `N_0 = TauCeti.StrandsAlgebra.torusRho₁₂TypeD`, one generator `a` at `ι₀` with `a → a` labelled
  `ρ₁₂`.

**The surgery map.** For every `n`, the map `TauCeti.StrandsAlgebra.torusSurgeryMap n` from `N_∞`
to the chain `torusChainTypeD n` of framing `-(n + 1)`, with generators `x` and `γ₀, …, γₙ`, is
`y ↦ ρ₂ ⊗ x + ∑ₗ ι₁ ⊗ γₗ`. It is a homomorphism
(`TauCeti.StrandsAlgebra.torusSurgeryMap_mem_morphisms`,
`TauCeti.StrandsAlgebra.morphismDifferential_torusSurgeryMap`): its differential from `y` to `γₗ`
has the term `ρ₂₃ ι₁` and one more term equal to `ρ₂₃`, either `ι₁ ρ₂₃` through `γₗ₊₁` or, for the
last generator, `ρ₂ ρ₃`, and the two cancel in characteristic two; the remaining products
`ρ₂₃ ρ₂` and `ρ₂ ρ₁` vanish. Its mapping cone is `TauCeti.StrandsAlgebra.torusSurgeryCone n`.

**The triangle `∞, -1, 0`.** For `n = 0` the cone has the generators `y, x, γ` and the arrows
`y → y` labelled `ρ₂₃`, `y → x` labelled `ρ₂`, `y → γ` labelled `ι₁` and `x → γ` labelled
`ρ₁ + ρ₃`. Cancelling the arrow `y → γ`, whose label is the idempotent, leaves the generator `x`
with the arrow `x → x` labelled `(ρ₁ + ρ₃) ρ₂ = ρ₁₂`, which is `N_0`. Accordingly the cone is
homotopy equivalent to `N_0`
(`TauCeti.StrandsAlgebra.exists_homotopyEquiv_torusRho₁₂TypeD_torusSurgeryCone_zero`), by the
morphisms

* `F : N_0 → cone`, `a ↦ (ρ₁ + ρ₃) ⊗ y + ι₀ ⊗ x`,
* `G : cone → N_0`, `x ↦ ι₀ ⊗ a`, `γ ↦ ρ₂ ⊗ a`, `y ↦ 0`,

with `F G = 1`, and the homotopy `H : γ ↦ ι₁ ⊗ y` with `∂H = G F + 1`, the inverse of the cancelled
arrow.

**The triangles `∞, -(n + 2), -(n + 1)`.** For every `n` the cone `torusSurgeryCone (n + 1)`, with
generators `y, x, γ₀, …, γₙ₊₁`, is homotopy equivalent to the chain `torusChainTypeD n` of framing
`-(n + 1)`, with generators `a, c₀, …, cₙ`
(`TauCeti.StrandsAlgebra.exists_homotopyEquiv_torusChainTypeD_torusSurgeryCone_succ`). Cancelling
the arrow `y → γₙ₊₁`, labelled `ι₁`, leaves the generators `x, γ₀, …, γₙ` with the arrows
`x → γ₀` labelled `ρ₁`, `x → γⱼ` labelled `ρ₃` for every `j ≤ n` (from `x → γₙ₊₁` labelled `ρ₃`
followed by the arrows `y → γⱼ`) and `γⱼ₊₁ → γⱼ` labelled `ρ₂₃`; the new arrow `x → x` is labelled
`ρ₃ ρ₂ = 0`. In the basis `cₗ = γ₀ + ⋯ + γₗ` this is the chain: `x → c₀` labelled `ρ₁`, `x → cₙ`
labelled `ρ₃` and `cₗ₊₁ → cₗ` labelled `ρ₂₃`. Accordingly the morphisms are

* `F : chain → cone`, `a ↦ ρ₃ ⊗ y + ι₀ ⊗ x`, `cₗ ↦ ∑_{j ≤ l} ι₁ ⊗ γⱼ`,
* `G : cone → chain`, `y ↦ 0`, `x ↦ ι₀ ⊗ a`, `γⱼ ↦ ι₁ ⊗ cⱼ + ι₁ ⊗ cⱼ₋₁` for `j ≤ n` (with
  `c₋₁ = 0`) and `γₙ₊₁ ↦ ρ₂ ⊗ a + ι₁ ⊗ cₙ`,

with `F G = 1`, and the homotopy `H : γₙ₊₁ ↦ ι₁ ⊗ y` with `∂H = G F + 1`. Together with the case
`n = 0` this gives the triangle of type `D` structures for each pair of consecutive framings
`-(n + 1)`, `-n` with `∞`, where `N_0 = torusRho₁₂TypeD` stands for framing `0`.

These are algebraic structures. Identifying them with the type `D` structures of the framed solid
tori defined by holomorphic curves and the long exact sequence obtained by pairing are not part of
this file.

## Main definitions

* `TauCeti.StrandsAlgebra.torusSurgeryMap`: the homomorphism from `N_∞` to the chain
  `torusChainTypeD n`.
* `TauCeti.StrandsAlgebra.torusSurgeryCone`: its mapping cone.

## Main results

* `TauCeti.StrandsAlgebra.morphismDifferential_torusSurgeryMap`: the surgery map is a cycle.
* `TauCeti.StrandsAlgebra.exists_homotopyEquiv_torusRho₁₂TypeD_torusSurgeryCone_zero`: for `n = 0`
  its mapping cone is homotopy equivalent to `N_0`, by a morphism `G` to `N_0` with the
  coefficients above.
* `TauCeti.StrandsAlgebra.exists_homotopyEquiv_torusChainTypeD_torusSurgeryCone_succ`: for `n + 1`
  its mapping cone is homotopy equivalent to the chain `torusChainTypeD n`, by a morphism `G` to
  the chain with the coefficients above.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer.
  Math. Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687),
  Chapter 11 (the type `D` structures of solid tori and the surgery exact triangle).
-/

public section

noncomputable section

namespace TauCeti

namespace StrandsAlgebra

open PointedMatchedCircle StrandDiagram

variable (R : Type*) [CommRing R]

/-- **The surgery map** of the solid-torus type `D` structures, from `N_∞ = torusRho₂₃TypeD` to the
chain `torusChainTypeD n`: it sends the generator `y` to `ρ₂ ⊗ x + ∑ₗ ι₁ ⊗ γₗ`, where `x = none`
and `γₗ = some l` are the generators of the chain. For `n = 0` its mapping cone
`torusSurgeryCone 0` is homotopy equivalent to `N_0 = torusRho₁₂TypeD`
(`TauCeti.StrandsAlgebra.exists_homotopyEquiv_torusRho₁₂TypeD_torusSurgeryCone_zero`). -/
def torusSurgeryMap (n : ℕ) :
    Matrix Unit (Option (Fin (n + 1))) (matchedSummand R genusOne.pair 1) :=
  Matrix.of fun _ ↦ fun
    | none => oneStrandChord R genusOne.pair (by decide : (1 : Fin 4) < 2)
    | some _ => oneStrandIdem R genusOne.pair (Set.rangeFactorization genusOne.pair 1)

@[simp]
theorem torusSurgeryMap_none (n : ℕ) (y : Unit) :
    torusSurgeryMap R n y none = oneStrandChord R genusOne.pair (by decide : (1 : Fin 4) < 2) :=
  (rfl)

@[simp]
theorem torusSurgeryMap_some (n : ℕ) (y : Unit) (l : Fin (n + 1)) :
    torusSurgeryMap R n y (some l) =
      oneStrandIdem R genusOne.pair (Set.rangeFactorization genusOne.pair 1) :=
  (rfl)

/-- The surgery map respects the idempotents: `ρ₂` runs from `ι₁` to `ι₀`. -/
theorem torusSurgeryMap_mem_morphisms (n : ℕ) :
    torusSurgeryMap R n ∈ (torusRho₂₃TypeD R).morphisms (torusChainTypeD R n) := by
  rw [TypeDStructure.mem_morphisms_iff]
  rintro - (_ | l) <;> simp [genusOne_pair_one, genusOne_pair_two]

/-- **The surgery map is a homomorphism**, over a ring of characteristic two. Its differential
from `y` to `γₗ` has the term `ρ₂₃ ι₁` and either the term `ι₁ ρ₂₃` through `γₗ₊₁` or, for the
last generator `γₙ`, the term `ρ₂ ρ₃`; these are all `ρ₂₃`, and the two terms cancel. The other
products `ρ₂₃ ρ₂` and `ρ₂ ρ₁` vanish. -/
theorem morphismDifferential_torusSurgeryMap [CharP R 2] (n : ℕ) :
    (torusRho₂₃TypeD R).morphismDifferential (torusChainTypeD R n) (torusSurgeryMap R n) = 0 := by
  refine Matrix.ext fun y x ↦ ?_
  simp only [TypeDStructure.morphismDifferential_apply, Matrix.add_apply, Matrix.mul_apply,
    Matrix.map_apply, matchedSummandDifferential_apply_of_le_one le_rfl, Fintype.sum_option,
    Fintype.sum_unique, Matrix.zero_apply]
  rcases x with _ | l
  · simp [oneStrandChord_mul_oneStrandChord_of_ne _ _ _ (by decide : (3 : Fin 4) ≠ 1)]
  · -- Only `γₗ₊₁` contributes to the sum over the generators of the chain.
    by_cases hl : l = Fin.last n
    · simp [hl, mul_add, sum_ite_val_eq, genusOne_pair_one, genusOne_pair_three,
        add_self_eq_zero_of_charTwo R,
        oneStrandChord_mul_oneStrandChord_of_ne _ _ _ (by decide : (2 : Fin 4) ≠ 0)]
    · have : (l : ℕ) + 1 < n + 1 := by
        have := Fin.val_lt_last hl
        omega
      simp [hl, this, sum_ite_val_eq, genusOne_pair_one, genusOne_pair_three,
        add_self_eq_zero_of_charTwo R,
        oneStrandChord_mul_oneStrandChord_of_ne _ _ _ (by decide : (2 : Fin 4) ≠ 0)]

/-- **The mapping cone of the surgery map** into `torusChainTypeD n`, the type `D` structure on the
generators `Unit ⊕ Option (Fin (n + 1))`, that is `y`, `x` and `γ₀, …, γₙ`, with the arrows of the
chain, `y → y` labelled `ρ₂₃`, `y → x` labelled `ρ₂` and `y → γₗ` labelled `ι₁` for every `l`. -/
abbrev torusSurgeryCone [CharP R 2] (n : ℕ) :
    TypeDStructure (matchedSummandDifferential R genusOne.pair 1) (oneStrandIdem R genusOne.pair)
      (Unit ⊕ Option (Fin (n + 1))) :=
  (torusRho₂₃TypeD R).cone (torusChainTypeD R n) (torusSurgeryMap R n)
    (torusSurgeryMap_mem_morphisms R n) (morphismDifferential_torusSurgeryMap R n)

/-- **The surgery exact triangle `∞, -1, 0` of the solid-torus type `D` structures.** Over a ring
of characteristic two, the type `D` structure `N_0 = torusRho₁₂TypeD` is homotopy equivalent to the
mapping cone `torusSurgeryCone 0` of the surgery map `torusSurgeryMap 0` from
`N_∞ = torusRho₂₃TypeD` to `N_{-1} = torusChainTypeD 0`. There are cycles `F` to the cone and `G`
back such that `F G` is the identity and `∂H = G F + 1` for some morphism `H`. For the generators
`y, x, γ` of the cone and `a` of `N_0`, the coefficients of `G` are `G y = 0`, `G x = ι₀ ⊗ a` and
`G γ = ρ₂ ⊗ a`, so on the summand `N_{-1}` of the cone, `G` is the second map of the triangle. -/
theorem exists_homotopyEquiv_torusRho₁₂TypeD_torusSurgeryCone_zero [CharP R 2] :
    ∃ F ∈ (torusRho₁₂TypeD R).morphisms (torusSurgeryCone R 0),
    ∃ G ∈ (torusSurgeryCone R 0).morphisms (torusRho₁₂TypeD R),
      (torusRho₁₂TypeD R).morphismDifferential (torusSurgeryCone R 0) F = 0 ∧
      (torusSurgeryCone R 0).morphismDifferential (torusRho₁₂TypeD R) G = 0 ∧
      F * G = (torusRho₁₂TypeD R).idMorphism ∧
      (∀ u v, G (.inl u) v = 0) ∧
      (∀ v, G (.inr none) v =
        oneStrandIdem R genusOne.pair (Set.rangeFactorization genusOne.pair 0)) ∧
      (∀ l v, G (.inr (some l)) v = oneStrandChord R genusOne.pair (by decide : (1 : Fin 4) < 2)) ∧
      ∃ H ∈ (torusSurgeryCone R 0).morphisms (torusSurgeryCone R 0),
        (torusSurgeryCone R 0).morphismDifferential (torusSurgeryCone R 0) H =
          G * F + (torusSurgeryCone R 0).idMorphism := by
  refine ⟨Matrix.of fun _ ↦ Sum.elim
      (fun _ ↦ oneStrandChord R genusOne.pair (by decide : (0 : Fin 4) < 1) +
        oneStrandChord R genusOne.pair (by decide : (2 : Fin 4) < 3))
      fun
        | none => oneStrandIdem R genusOne.pair (Set.rangeFactorization genusOne.pair 0)
        | some _ => 0, ?memF,
    Matrix.of fun u _ ↦ match u with
      | .inl _ => 0
      | .inr none => oneStrandIdem R genusOne.pair (Set.rangeFactorization genusOne.pair 0)
      | .inr (some _) => oneStrandChord R genusOne.pair (by decide : (1 : Fin 4) < 2), ?memG,
    ?cycleF, ?cycleG, ?FG, fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl,
    Matrix.of fun u v ↦ match u, v with
      | .inr (some _), .inl _ =>
        oneStrandIdem R genusOne.pair (Set.rangeFactorization genusOne.pair 1)
      | _, _ => 0, ?memH, ?dH⟩
  -- `F`, `G` and `H` respect the idempotents, checked entrywise.
  case memF | memG | memH =>
    rw [TypeDStructure.mem_morphisms_iff]
    intro u v
    rcases u with u | (_ | l) <;> rcases v with v | (_ | l') <;> (try fin_cases l) <;>
      (try fin_cases l') <;> simp [mul_add, add_mul, genusOne_pair_zero, genusOne_pair_one,
        genusOne_pair_two, genusOne_pair_three]
  -- The cycle conditions, `F G = 1` and `∂H = G F + 1` are identities between explicit matrices
  -- over the torus algebra, checked entrywise. In `∂F = 0` the entry at `x` is
  -- `(ρ₁ + ρ₃) ρ₂ + ρ₁₂ = 0`; in `∂H = G F + 1` the entry from `γ` to `y` is `ρ₂ (ρ₁ + ρ₃) = ρ₂₃`,
  -- matching the term `ι₁ ρ₂₃` of `H δ`.
  case cycleF | cycleG | FG | dH =>
    refine Matrix.ext fun u v ↦ ?_
    simp only [TypeDStructure.morphismDifferential_apply, Matrix.add_apply, Matrix.mul_apply,
      Matrix.map_apply, matchedSummandDifferential_apply_of_le_one le_rfl, Fintype.sum_sum_type,
      Fintype.sum_option, Fintype.sum_unique, Matrix.zero_apply]
    rcases u with u | (_ | l) <;> rcases v with v | (_ | l') <;> (try fin_cases l) <;>
      (try fin_cases l') <;>
      simp [Fin.default_eq_zero, genusOne_pair_zero, genusOne_pair_one, genusOne_pair_two,
        genusOne_pair_three, add_self_eq_zero_of_charTwo R, mul_add, add_mul,
        oneStrandChord_mul_oneStrandChord_of_ne _ _ _ (by decide : (3 : Fin 4) ≠ 1),
        oneStrandChord_mul_oneStrandChord_of_ne _ _ _ (by decide : (2 : Fin 4) ≠ 0)]

/-! ### The triangles `∞, -(n + 2), -(n + 1)` -/

/-- The morphism `F` from the chain `torusChainTypeD n` to the cone `torusSurgeryCone (n + 1)`:
`a ↦ ρ₃ ⊗ y + ι₀ ⊗ x` and `cₗ ↦ ∑_{j ≤ l} ι₁ ⊗ γⱼ`. -/
private def chainToSurgeryConeSucc (n : ℕ) :
    Matrix (Option (Fin (n + 1))) (Unit ⊕ Option (Fin (n + 2)))
      (matchedSummand R genusOne.pair 1) :=
  Matrix.of fun u v ↦ match u, v with
    | none, .inl _ => oneStrandChord R genusOne.pair (by decide : (2 : Fin 4) < 3)
    | none, .inr none => oneStrandIdem R genusOne.pair (Set.rangeFactorization genusOne.pair 0)
    | some l, .inr (some j) =>
      if (j : ℕ) ≤ l then oneStrandIdem R genusOne.pair (Set.rangeFactorization genusOne.pair 1)
      else 0
    | _, _ => 0

/-- The morphism `G` from the cone `torusSurgeryCone (n + 1)` to the chain `torusChainTypeD n`:
`y ↦ 0`, `x ↦ ι₀ ⊗ a`, `γⱼ ↦ ι₁ ⊗ cⱼ + ι₁ ⊗ cⱼ₋₁` and `γₙ₊₁ ↦ ρ₂ ⊗ a + ι₁ ⊗ cₙ`. -/
private def surgeryConeSuccToChain (n : ℕ) :
    Matrix (Unit ⊕ Option (Fin (n + 2))) (Option (Fin (n + 1)))
      (matchedSummand R genusOne.pair 1) :=
  Matrix.of fun u v ↦ match u, v with
    | .inr none, none => oneStrandIdem R genusOne.pair (Set.rangeFactorization genusOne.pair 0)
    | .inr (some j), none =>
      if (j : ℕ) = n + 1 then oneStrandChord R genusOne.pair (by decide : (1 : Fin 4) < 2) else 0
    | .inr (some j), some l =>
      (if (j : ℕ) = l then oneStrandIdem R genusOne.pair (Set.rangeFactorization genusOne.pair 1)
        else 0) +
      if (j : ℕ) = l + 1 then oneStrandIdem R genusOne.pair (Set.rangeFactorization genusOne.pair 1)
      else 0
    | _, _ => 0

/-- The homotopy `H` on the cone `torusSurgeryCone (n + 1)`, with the single coefficient `ι₁` from
`γₙ₊₁` to `y`: the inverse of the cancelled arrow `y → γₙ₊₁`. -/
private def surgeryConeSuccHomotopy (n : ℕ) :
    Matrix (Unit ⊕ Option (Fin (n + 2))) (Unit ⊕ Option (Fin (n + 2)))
      (matchedSummand R genusOne.pair 1) :=
  Matrix.of fun u v ↦ match u, v with
    | .inr (some j), .inl _ =>
      if (j : ℕ) = n + 1 then oneStrandIdem R genusOne.pair (Set.rangeFactorization genusOne.pair 1)
      else 0
    | _, _ => 0

/-- `F`, `G` and `H` respect the idempotents, checked entrywise. -/
private theorem mem_morphisms_surgeryConeSucc [CharP R 2] (n : ℕ) :
    chainToSurgeryConeSucc R n ∈ (torusChainTypeD R n).morphisms (torusSurgeryCone R (n + 1)) ∧
      surgeryConeSuccToChain R n ∈
        (torusSurgeryCone R (n + 1)).morphisms (torusChainTypeD R n) ∧
      surgeryConeSuccHomotopy R n ∈
        (torusSurgeryCone R (n + 1)).morphisms (torusSurgeryCone R (n + 1)) := by
  simp only [TypeDStructure.mem_morphisms_iff, Sum.forall, Option.forall]
  repeat' first | intro _ | apply And.intro
  all_goals simp [chainToSurgeryConeSucc, surgeryConeSuccToChain, surgeryConeSuccHomotopy,
    mul_add, add_mul, mul_ite, ite_mul, genusOne_pair_zero, genusOne_pair_one, genusOne_pair_two,
    genusOne_pair_three]

/-- The cycle conditions, `F G = 1` and `∂H = G F + 1` for the morphisms `F`, `G` and `H`. These
are identities between explicit matrices over the torus algebra, checked entrywise. The sums over
the generators `γⱼ` and `cₗ` are evaluated by `TauCeti.sum_ite_val_add`, leaving a case analysis
on the indices in which every surviving term appears twice and cancels in characteristic two. -/
private theorem surgeryConeSucc_identities [CharP R 2] (n : ℕ) :
    (torusChainTypeD R n).morphismDifferential (torusSurgeryCone R (n + 1))
        (chainToSurgeryConeSucc R n) = 0 ∧
      (torusSurgeryCone R (n + 1)).morphismDifferential (torusChainTypeD R n)
        (surgeryConeSuccToChain R n) = 0 ∧
      chainToSurgeryConeSucc R n * surgeryConeSuccToChain R n =
        (torusChainTypeD R n).idMorphism ∧
      (torusSurgeryCone R (n + 1)).morphismDifferential (torusSurgeryCone R (n + 1))
          (surgeryConeSuccHomotopy R n) =
        surgeryConeSuccToChain R n * chainToSurgeryConeSucc R n +
          (torusSurgeryCone R (n + 1)).idMorphism := by
  simp only [← Matrix.ext_iff, Sum.forall, Option.forall]
  repeat' first | intro _ | apply And.intro
  -- Evaluate every entry. This is `simp only` since `split_ifs` follows it, which the flexible
  -- linter forbids after a plain `simp`. `ite_ite_distrib_right` moves the guards `j ≤ l` of `F`
  -- inside the indicators of `G`, so that `sum_ite_val_add` and its `j = 0` cases evaluate the
  -- sums; it is pinned to these guards because, unpinned, it loops on the nested indicators.
  all_goals simp only [TypeDStructure.morphismDifferential_apply, Matrix.add_apply,
    Matrix.mul_apply, Matrix.map_apply, matchedSummandDifferential_apply_of_le_one le_rfl,
    Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_unique, Matrix.zero_apply,
    TypeDStructure.idMorphism_apply, chainToSurgeryConeSucc, surgeryConeSuccToChain,
    surgeryConeSuccHomotopy, Matrix.of_apply, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    TypeDStructure.cone_coeff, TypeDStructure.cone_idem, Sum.elim_inl, Sum.elim_inr,
    torusChainTypeD_coeff_none_right, torusChainTypeD_coeff_none_some,
    torusChainTypeD_coeff_some_some, torusChainTypeD_idem_none, torusChainTypeD_idem_some,
    torusRho₂₃TypeD_coeff, torusRho₂₃TypeD_idem, torusSurgeryMap_none, torusSurgeryMap_some,
    Set.subtypeVal_rangeFactorization, genusOne_pair_zero, genusOne_pair_one, genusOne_pair_two,
    genusOne_pair_three, oneStrandIdem_mul_oneStrandIdem, oneStrandIdem_mul_oneStrandChord,
    oneStrandChord_mul_oneStrandIdem, oneStrandChord_mul_oneStrandChord,
    oneStrandChord_mul_oneStrandChord_of_ne _ _ _ (by decide : (3 : Fin 4) ≠ 1),
    oneStrandChord_mul_oneStrandChord_of_ne _ _ _ (by decide : (2 : Fin 4) ≠ 0),
    add_self_eq_zero_of_charTwo R, mul_add, add_mul, mul_ite, ite_mul, mul_zero, zero_mul,
    add_zero, zero_add, add_eq_left, ite_self, Finset.sum_add_distrib, Finset.sum_const_zero,
    Fin.isValue, Option.some.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte, ite_add_zero,
    Fin.ext_iff, Fin.val_zero, Fin.val_last, ite_ite_distrib_right (p := (_ : ℕ) ≤ _),
    sum_ite_val_add, sum_ite_val_eq, sum_ite_eq_val]
  -- Split on the remaining index conditions: the branches with inconsistent conditions on the
  -- indices close by `omega`, and in the others the two sides agree up to the order of the
  -- summands and terms occurring twice, which cancel in characteristic two.
  all_goals split_ifs
  all_goals first
    | omega
    | simp [add_self_eq_zero_of_charTwo R, add_comm]

/-- **The surgery exact triangle `∞, -(n + 2), -(n + 1)` of the solid-torus type `D`
structures.** Over a ring of characteristic two, the chain `torusChainTypeD n` of framing
`-(n + 1)`, with generators `a` and `c₀, …, cₙ`, is homotopy equivalent to the mapping cone
`torusSurgeryCone (n + 1)` of the surgery map from `N_∞ = torusRho₂₃TypeD` to the chain
`torusChainTypeD (n + 1)` of framing `-(n + 2)`, with generators `y`, `x` and `γ₀, …, γₙ₊₁`. There
are cycles `F` to the cone and `G` back such that `F G` is the identity and `∂H = G F + 1` for some
morphism `H`. The coefficients of `G` are `G y = 0`, `G x = ι₀ ⊗ a`,
`G γⱼ = ι₁ ⊗ cⱼ + ι₁ ⊗ cⱼ₋₁` for `j ≤ n` (with `c₋₁ = 0`) and `G γₙ₊₁ = ρ₂ ⊗ a + ι₁ ⊗ cₙ`, so on
the summand `torusChainTypeD (n + 1)` of the cone, `G` is the second map of the triangle. -/
theorem exists_homotopyEquiv_torusChainTypeD_torusSurgeryCone_succ [CharP R 2] (n : ℕ) :
    ∃ F ∈ (torusChainTypeD R n).morphisms (torusSurgeryCone R (n + 1)),
    ∃ G ∈ (torusSurgeryCone R (n + 1)).morphisms (torusChainTypeD R n),
      (torusChainTypeD R n).morphismDifferential (torusSurgeryCone R (n + 1)) F = 0 ∧
      (torusSurgeryCone R (n + 1)).morphismDifferential (torusChainTypeD R n) G = 0 ∧
      F * G = (torusChainTypeD R n).idMorphism ∧
      (∀ u v, G (.inl u) v = 0) ∧
      G (.inr none) none =
        oneStrandIdem R genusOne.pair (Set.rangeFactorization genusOne.pair 0) ∧
      (∀ l, G (.inr none) (some l) = 0) ∧
      (∀ j, G (.inr (some j)) none =
        if (j : ℕ) = n + 1 then oneStrandChord R genusOne.pair (by decide : (1 : Fin 4) < 2)
        else 0) ∧
      (∀ j l, G (.inr (some j)) (some l) =
        (if (j : ℕ) = l then oneStrandIdem R genusOne.pair (Set.rangeFactorization genusOne.pair 1)
          else 0) +
        if (j : ℕ) = l + 1 then
          oneStrandIdem R genusOne.pair (Set.rangeFactorization genusOne.pair 1)
        else 0) ∧
      ∃ H ∈ (torusSurgeryCone R (n + 1)).morphisms (torusSurgeryCone R (n + 1)),
        (torusSurgeryCone R (n + 1)).morphismDifferential (torusSurgeryCone R (n + 1)) H =
          G * F + (torusSurgeryCone R (n + 1)).idMorphism :=
  have ⟨hF, hG, hH⟩ := mem_morphisms_surgeryConeSucc R n
  have ⟨hFc, hGc, hFG, hH'⟩ := surgeryConeSucc_identities R n
  ⟨_, hF, _, hG, hFc, hGc, hFG, fun _ _ ↦ rfl, rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl,
    _, hH, hH'⟩

end StrandsAlgebra

end TauCeti
