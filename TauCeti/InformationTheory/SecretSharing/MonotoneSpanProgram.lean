/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Probability.UniformOn
public import TauCeti.InformationTheory.SecretSharing
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# Monotone span programs and linear secret-sharing schemes

A *monotone span program* over a semiring `F` consists of a matrix `M : Matrix ι (Fin (b + 1)) F`
and a row-labelling `ρ : ι → P` assigning each row to a party. The program accepts a finite set
`B` of parties (`TauCeti.MspAccepts M ρ B`) when the first standard unit vector `Pi.single 0 1`
lies in the `F`-span of the rows of `M` labelled by members of `B`. The accepted sets form an
upper set (`TauCeti.isUpperSet_mspAccepts`), and over a nontrivial semiring the empty set is not
accepted (`TauCeti.not_mspAccepts_empty`).

When `F` and `ι` are finite, the associated linear secret-sharing scheme `TauCeti.mspScheme M ρ`
draws a random vector `r : Fin b → F` uniformly at random and gives each party `j` the entries
`(M *ᵥ Fin.cons s r) x` in the rows `x` labelled by `j`.

* On every accepted set `B`, a linear combination of the rows of `B` equal to `Pi.single 0 1`
  linearly reconstructs the secret `s` from the shares of `B` (`TauCeti.isCorrectOn_mspScheme`),
  requiring only `[Semiring F]`.
* Over a division ring `F`, a set `T` is not accepted if and only if there is a vector
  `z : Fin (b + 1) → F` with `z 0 = 1` orthogonal to all rows labelled by `T`
  (`TauCeti.not_mspAccepts_iff_exists_mulVec_eq_zero`). Translating the random string by
  `r ↦ r + (Fin.tail z · * (s₁ - s₂))` is a bijection on `Fin b → F` preserving the shares of `T`
  while shifting the secret from `s₂` to `s₁`, so the uniform law gives perfect privacy
  (`TauCeti.isPrivateOn_mspScheme`).
* Combining correctness and privacy, `mspScheme M ρ` realizes the accepted family
  `{B | MspAccepts M ρ B}` (`TauCeti.realizes_mspScheme`).

## Main definitions

* `TauCeti.MspAccepts M ρ B`: the acceptance predicate of the monotone span program `(M, ρ)`.
* `TauCeti.mspScheme M ρ`: the linear distribution scheme of `(M, ρ)`.

## Main statements

* `TauCeti.isUpperSet_mspAccepts`, `TauCeti.not_mspAccepts_empty`: the accepted family is an upper
  set and excludes `∅` when `F` is nontrivial.
* `TauCeti.not_mspAccepts_iff_exists_mulVec_eq_zero`: dual-vector characterization of
  non-acceptance over a division ring.
* `TauCeti.isCorrectOn_mspScheme`: linear correctness on every accepted set.
* `TauCeti.isPrivateOn_mspScheme`: perfect privacy on every non-accepted set over a division ring.
* `TauCeti.realizes_mspScheme`: `mspScheme M ρ` realizes `{B | MspAccepts M ρ B}`.
* `TauCeti.isCorrectOn_mspScheme_iff`, `TauCeti.isPrivateOn_mspScheme_iff`: exact
  characterizations of correctness and privacy for `mspScheme M ρ`.

## References

* A. Beimel, *Secret-sharing schemes: a survey*, Coding and Cryptology (IWCC 2011), LNCS 6639;
  numbering of the author's copy: Section 3.5, Definition 4 and Claim 2, pp. 11–12.
* M. Karchmer and A. Wigderson, *On span programs*, Proc. 8th IEEE Structure in Complexity Theory
  Conference (1993), 102–111.
-/

open Finset MeasureTheory ProbabilityTheory

public section

namespace TauCeti

/-! ### Acceptance of a monotone span program -/

section Accept

variable {P F ι : Type*} [Semiring F] {b : ℕ}

/-- A monotone span program with matrix `M` over `F` and row-labelling `ρ : ι → P` accepts a
finite set `B` of parties when the first unit vector `Pi.single 0 1` lies in the `F`-span of the
rows of `M` labelled by members of `B`. -/
def MspAccepts (M : Matrix ι (Fin (b + 1)) F) (ρ : ι → P) (B : Finset P) : Prop :=
  Pi.single 0 1 ∈ Submodule.span F (Set.range fun x : {x // ρ x ∈ B} => M x)

/-- Unfolding lemma for `MspAccepts`. -/
theorem mspAccepts_def (M : Matrix ι (Fin (b + 1)) F) (ρ : ι → P) (B : Finset P) :
    MspAccepts M ρ B ↔
      Pi.single 0 1 ∈ Submodule.span F (Set.range fun x : {x // ρ x ∈ B} => M x) :=
  Iff.rfl

/-- A monotone span program accepts `B` if and only if some finitely supported `F`-linear
combination of the rows labelled by members of `B` equals `Pi.single 0 1`. -/
theorem mspAccepts_iff_exists_finsupp (M : Matrix ι (Fin (b + 1)) F) (ρ : ι → P) (B : Finset P) :
    MspAccepts M ρ B ↔
      ∃ w : {x // ρ x ∈ B} →₀ F, w.sum (fun x c => c • M x) = Pi.single 0 1 := by
  rw [mspAccepts_def, Finsupp.mem_span_range_iff_exists_finsupp]

/-- Acceptance of a monotone span program is monotone in the set of parties. -/
theorem MspAccepts.mono {M : Matrix ι (Fin (b + 1)) F} {ρ : ι → P} {B C : Finset P}
    (h : MspAccepts M ρ B) (hBC : B ⊆ C) : MspAccepts M ρ C := by
  refine Submodule.span_mono ?_ h
  rintro _ ⟨⟨x, hx⟩, rfl⟩
  exact ⟨⟨x, hBC hx⟩, rfl⟩

/-- The family of sets accepted by a monotone span program is an upper set. -/
theorem isUpperSet_mspAccepts (M : Matrix ι (Fin (b + 1)) F) (ρ : ι → P) :
    IsUpperSet {B | MspAccepts M ρ B} :=
  fun _ _ hBC hB => hB.mono hBC

/-- Over a nontrivial semiring, a monotone span program does not accept the empty set of
parties. -/
@[simp]
theorem not_mspAccepts_empty [Nontrivial F] (M : Matrix ι (Fin (b + 1)) F) (ρ : ι → P) :
    ¬MspAccepts M ρ ∅ := by
  rw [mspAccepts_def]
  have hempty : (Set.range fun x : {x // ρ x ∈ (∅ : Finset P)} => M x) = ∅ := by
    ext v
    simp
  rw [hempty, Submodule.span_empty, Submodule.mem_bot]
  exact fun h => one_ne_zero (α := F) (by simpa using congrFun h 0)

end Accept

/-- Over a division ring, a monotone span program does not accept `T` if and only if there is a
vector `z : Fin (b + 1) → F` with first coordinate `z 0 = 1` that is orthogonal to every row of
`M` labelled by a member of `T`. -/
theorem not_mspAccepts_iff_exists_mulVec_eq_zero {P F ι : Type*} [DivisionRing F] {b : ℕ}
    (M : Matrix ι (Fin (b + 1)) F) (ρ : ι → P) (T : Finset P) :
    ¬MspAccepts M ρ T ↔ ∃ z : Fin (b + 1) → F, z 0 = 1 ∧ ∀ x, ρ x ∈ T → M.mulVec z x = 0 := by
  constructor
  · intro hT
    obtain ⟨f, hfx, hfbot⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
      (p := Submodule.span F (Set.range fun x : {x // ρ x ∈ T} => M x)) hT inferInstance
    let c : F := (f (Pi.single 0 1))⁻¹
    refine ⟨fun k => f (Pi.single k 1) * c, mul_inv_cancel₀ hfx, fun x hx => ?_⟩
    have hMx : f (M x) = 0 := by
      have hmem : f (M x) ∈ (Submodule.span F (Set.range fun y : {y // ρ y ∈ T} => M y)).map f :=
        ⟨M x, Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩, rfl⟩
      rwa [hfbot, Submodule.mem_bot] at hmem
    calc M.mulVec (fun k => f (Pi.single k 1) * c) x
      _ = ∑ k : Fin (b + 1), M x k * (f (Pi.single k 1) * c) := by
        simp only [Matrix.mulVec, dotProduct]
      _ = (∑ k : Fin (b + 1), M x k * f (Pi.single k 1)) * c := by
        simp only [← mul_assoc, Finset.sum_mul]
      _ = f (∑ k : Fin (b + 1), M x k • Pi.single k 1) * c := by
        simp [map_sum, map_smul, smul_eq_mul]
      _ = 0 := by rw [← pi_eq_sum_univ' (M x), hMx, zero_mul]
  · rintro ⟨z, hz0, hz⟩ hacc
    obtain ⟨w, hw⟩ := (mspAccepts_iff_exists_finsupp M ρ T).1 hacc
    have hdot : (w.sum fun x c => c • M x) ⬝ᵥ z = 1 := by
      rw [hw, single_dotProduct, one_mul, hz0]
    have hzero : (w.sum fun x c => c • M x) ⬝ᵥ z = 0 := by
      simp only [Finsupp.sum, sum_dotProduct, smul_dotProduct, smul_eq_mul]
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [← Matrix.mulVec, hz x.val x.property, mul_zero]
    exact one_ne_zero (hdot.symm.trans hzero)

/-! ### The linear scheme of a monotone span program -/

section Scheme

variable {P F ι : Type*} [Semiring F] [Finite F] [MeasurableSpace F]
  [MeasurableSingletonClass F] [Finite ι] {b : ℕ}

/-- The linear secret-sharing scheme of a monotone span program `(M, ρ)`: the random strings are
vectors `r : Fin b → F` with the uniform law, the share type of party `j` is `{x // ρ x = j} → F`,
and party `j` receives the entries `(M *ᵥ Fin.cons s r) x` in the rows `x` labelled by `j`. It is
an abbreviation so that its random strings and share types are reducibly `Fin b → F` and
`{x // ρ x = j} → F`. -/
noncomputable abbrev mspScheme (M : Matrix ι (Fin (b + 1)) F) (ρ : ι → P) :
    DistributionScheme P F where
  Rand := Fin b → F
  law := uniformOn Set.univ
  Share j := {x // ρ x = j} → F
  share s r _ x := M.mulVec (Fin.cons s r) x.val

/-- The law of the random strings of `mspScheme` is uniform. -/
@[simp]
theorem mspScheme_law (M : Matrix ι (Fin (b + 1)) F) (ρ : ι → P) :
    (mspScheme M ρ).law = uniformOn Set.univ :=
  (rfl)

/-- Party `j` receives `(M *ᵥ Fin.cons s r) x` at each row `x` labelled by `j`. -/
theorem mspScheme_share (M : Matrix ι (Fin (b + 1)) F) (ρ : ι → P) (s : F) (r : Fin b → F)
    (j : P) (x : {x // ρ x = j}) :
    (mspScheme M ρ).share s r j x = M.mulVec (Fin.cons s r) x.val :=
  (rfl)

/-! ### Correctness -/

/-- The scheme of a monotone span program is correct on every accepted set `B` of parties: any
linear combination of the rows labelled by `B` equal to `Pi.single 0 1` linearly reconstructs the
secret from the shares of `B`. -/
theorem isCorrectOn_mspScheme {M : Matrix ι (Fin (b + 1)) F} {ρ : ι → P} {B : Finset P}
    (hB : MspAccepts M ρ B) : (mspScheme M ρ).IsCorrectOn B := by
  obtain ⟨w, hw⟩ := (mspAccepts_iff_exists_finsupp M ρ B).1 hB
  refine DistributionScheme.isCorrectOn_iff.2
    ⟨fun v => w.sum fun x c => c * v ⟨ρ x.val, x.property⟩ ⟨x.val, rfl⟩,
      fun s => .of_forall fun r => ?_⟩
  have hrecon : (w.sum fun x c => c * M.mulVec (Fin.cons s r) x.val) =
      (w.sum fun x c => c • M x) ⬝ᵥ Fin.cons s r := by
    simp [Finsupp.sum, sum_dotProduct, smul_dotProduct, Matrix.mulVec]
  simp only [DistributionScheme.sharesOn_apply]
  rw [hrecon, hw, single_dotProduct, one_mul, Fin.cons_zero]

end Scheme

/-! ### Privacy and realization -/

section Realize

variable {P F ι : Type*} [DivisionRing F] [Finite F] [MeasurableSpace F]
  [MeasurableSingletonClass F] [Finite ι] {b : ℕ}

/-- The scheme of a monotone span program over a division ring is perfectly private on every set
`T` of parties not accepted by the program. -/
theorem isPrivateOn_mspScheme {M : Matrix ι (Fin (b + 1)) F} {ρ : ι → P} {T : Finset P}
    (hT : ¬MspAccepts M ρ T) : (mspScheme M ρ).IsPrivateOn T := by
  obtain ⟨z, hz0, hz⟩ := (not_mspAccepts_iff_exists_mulVec_eq_zero M ρ T).1 hT
  refine DistributionScheme.isPrivateOn_iff.2 fun s₁ s₂ v => ?_
  let shift : Fin b → F := fun k => z k.succ * (s₁ - s₂)
  let e : (Fin b → F) ≃ (Fin b → F) := Equiv.addRight shift
  have hcons (r : Fin b → F) :
      Fin.cons s₁ (e r) = Fin.cons s₂ r + fun k => z k * (s₁ - s₂) := by
    ext k
    refine Fin.cases ?_ (fun i => ?_) k
    · simp [hz0]
    · simp [e, shift]
  have hshares (r : Fin b → F) :
      (mspScheme M ρ).sharesOn T s₁ (e r) = (mspScheme M ρ).sharesOn T s₂ r := by
    ext j x
    rw [DistributionScheme.sharesOn_apply, DistributionScheme.sharesOn_apply, mspScheme_share,
      mspScheme_share, hcons, Matrix.mulVec_add]
    have hshift : M.mulVec (fun k => z k * (s₁ - s₂)) x.val = 0 := by
      have hmul : M.mulVec (fun k => z k * (s₁ - s₂)) x.val = M.mulVec z x.val * (s₁ - s₂) := by
        simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]
      rw [hmul, hz x.val (x.property.symm ▸ j.property), zero_mul]
    simp [hshift]
  have hset : {r | (mspScheme M ρ).sharesOn T s₂ r = v} =
      e ⁻¹' {r | (mspScheme M ρ).sharesOn T s₁ r = v} := by
    ext r
    simp [hshares]
  rw [hset, mspScheme_law, (Equiv.measurePreserving_uniformOn_univ e
    (measurable_of_finite _)).measure_preimage (Set.toFinite _).measurableSet.nullMeasurableSet]

/-- The scheme of a monotone span program over a division ring realizes the family of sets the
program accepts. -/
theorem realizes_mspScheme (M : Matrix ι (Fin (b + 1)) F) (ρ : ι → P) :
    (mspScheme M ρ).Realizes {B | MspAccepts M ρ B} :=
  DistributionScheme.realizes_iff.2 ⟨fun _ hB => isCorrectOn_mspScheme hB,
    fun _ hT => isPrivateOn_mspScheme hT⟩

/-- Over a division ring, the scheme of a monotone span program is correct on `B` if and only if
the program accepts `B`. -/
theorem isCorrectOn_mspScheme_iff {M : Matrix ι (Fin (b + 1)) F} {ρ : ι → P} {B : Finset P} :
    (mspScheme M ρ).IsCorrectOn B ↔ MspAccepts M ρ B :=
  ⟨fun h => by_contra fun hnot => not_subsingleton F
    (DistributionScheme.subsingleton_of_isCorrectOn_of_isPrivateOn h (isPrivateOn_mspScheme hnot)),
    isCorrectOn_mspScheme⟩

/-- Over a division ring, the scheme of a monotone span program is perfectly private on `T` if and
only if the program does not accept `T`. -/
theorem isPrivateOn_mspScheme_iff {M : Matrix ι (Fin (b + 1)) F} {ρ : ι → P} {T : Finset P} :
    (mspScheme M ρ).IsPrivateOn T ↔ ¬MspAccepts M ρ T :=
  ⟨fun h hacc => not_subsingleton F
    (DistributionScheme.subsingleton_of_isCorrectOn_of_isPrivateOn (isCorrectOn_mspScheme hacc) h),
    isPrivateOn_mspScheme⟩

end Realize

end TauCeti
