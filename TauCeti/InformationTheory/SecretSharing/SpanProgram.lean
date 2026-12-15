/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.Probability.UniformOn
public import TauCeti.InformationTheory.SecretSharing
import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# Monotone span programs and their secret-sharing schemes

A *monotone span program* over a semiring `F` is a matrix `M` with rows indexed by a type `ι` and
columns `Fin (b + 1)`, together with a labelling `ρ : ι → P` of its rows by parties. It *accepts*
a finite set `B` of parties, `MspAccepts M ρ B`, when the first unit vector `Pi.single 0 1` lies
in the span of the rows labelled by members of `B`. The accepted family is closed under supersets
and, over a nontrivial semiring, does not contain `∅`.

For a finite type `ι` of rows and a finite semiring `F`, the scheme `mspScheme M ρ` draws a
random string `r : Fin b → F` uniformly at random and, for the secret `s`, hands party `j` the
entries of `M (s, r)` in the rows labelled by `j`, where `(s, r)` is the vector `Fin.cons s r`.

Over a finite field, the scheme realizes exactly the family the program accepts:

* if `Pi.single 0 1` is a combination of the rows of `B`, the same combination of the shares of
  `B` is the first coordinate `s` of `(s, r)`, so the shares of `B` determine the secret (over any
  semiring);
* if it is not, some vector `(1, z)` is orthogonal to every row of `B` (a linear form separating
  `Pi.single 0 1` from the span of these rows). Then the translation `r ↦ r + (s' - s) • z`
  of the random strings carries the share vectors of `B` for the secret `s` to those for `s'`,
  and the uniform law does not see the translation.

## Main definitions

* `TauCeti.MspAccepts M ρ B`: the monotone span program `(M, ρ)` accepts the set `B` of parties.
* `TauCeti.mspScheme M ρ`: the secret-sharing scheme of the program `(M, ρ)`.

## Main statements

* `TauCeti.MspAccepts.mono`, `TauCeti.not_mspAccepts_empty`: the accepted family is closed under
  supersets and does not contain `∅`.
* `TauCeti.MspAccepts.apply_zero_eq`: if `(M, ρ)` accepts `B`, the products of the rows of `B`
  with a vector determine its first coordinate.
* `TauCeti.not_mspAccepts_iff`: over a field, `(M, ρ)` rejects `B` exactly when some vector
  `Fin.cons 1 z` is orthogonal to every row of `B`.
* `TauCeti.isCorrectOn_mspScheme_iff`, `TauCeti.isPrivateOn_mspScheme_iff`: over a finite field,
  the scheme is correct on the accepted sets and perfectly private on the rejected ones.
* `TauCeti.realizes_mspScheme`: over a finite field, the scheme of a monotone span program
  realizes the family of sets it accepts.

## References

* A. Beimel, *Secret-sharing schemes: a survey*, Coding and Cryptology (IWCC 2011), LNCS 6639;
  numbering of the author's copy: Definition 4 (monotone span programs) and Claim 2 (the scheme
  of a monotone span program realizes the family it accepts).
* M. Karchmer and A. Wigderson, *On span programs*, Proc. 8th IEEE Structure in Complexity
  Theory (1993), who introduced monotone span programs. The linear schemes they describe go back
  to E. F. Brickell (1989).
-/

open MeasureTheory ProbabilityTheory Matrix

public section

namespace TauCeti

variable {P ι F : Type*} {b : ℕ}

/-! ### Acceptance -/

section Accepts

variable [Semiring F] {M : Matrix ι (Fin (b + 1)) F} {ρ : ι → P} {B C : Finset P}

/-- The monotone span program with matrix `M` and row labelling `ρ` *accepts* the finite set `B`
of parties when the first unit vector lies in the span of the rows labelled by members of `B`. -/
def MspAccepts (M : Matrix ι (Fin (b + 1)) F) (ρ : ι → P) (B : Finset P) : Prop :=
  (Pi.single 0 1 : Fin (b + 1) → F) ∈ Submodule.span F (M.row '' {x | ρ x ∈ B})

/-- Unfolding lemma for `MspAccepts`. -/
theorem mspAccepts_iff :
    MspAccepts M ρ B ↔
      (Pi.single 0 1 : Fin (b + 1) → F) ∈ Submodule.span F (M.row '' {x | ρ x ∈ B}) :=
  Iff.rfl

/-- A monotone span program accepting `B` accepts every larger set of parties. -/
theorem MspAccepts.mono (h : MspAccepts M ρ B) (hBC : B ⊆ C) : MspAccepts M ρ C := by
  have hs : {x | ρ x ∈ B} ⊆ {x | ρ x ∈ C} := fun _ hx => hBC hx
  exact mspAccepts_iff.2 (Submodule.span_mono (Set.image_mono hs) (mspAccepts_iff.1 h))

/-- Over a nontrivial semiring, a monotone span program does not accept the empty set. -/
theorem not_mspAccepts_empty [Nontrivial F] : ¬MspAccepts M ρ ∅ := by
  simp [mspAccepts_iff]

/-- If a monotone span program accepts `B`, the products of the rows labelled by members of `B`
with a vector determine the first coordinate of the vector. -/
theorem MspAccepts.apply_zero_eq (h : MspAccepts M ρ B) {v w : Fin (b + 1) → F}
    (hvw : ∀ x, ρ x ∈ B → M x ⬝ᵥ v = M x ⬝ᵥ w) : v 0 = w 0 := by
  -- The vectors `u` with `u ⬝ᵥ v = u ⬝ᵥ w` form a submodule containing the rows of `B`.
  have key : ∀ u ∈ Submodule.span F (M.row '' {x | ρ x ∈ B}), u ⬝ᵥ v = u ⬝ᵥ w := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨x, hx, rfl⟩ := hu
      rw [row_apply']
      exact hvw x hx
    | zero => simp
    | add u u' _ _ hu hu' => simp [add_dotProduct, hu, hu']
    | smul c u _ hu => simp [smul_dotProduct, hu]
  simpa using key _ h

end Accepts

section Field

variable [Field F] {M : Matrix ι (Fin (b + 1)) F} {ρ : ι → P} {B : Finset P}

/-- Over a field, a monotone span program rejects `B` exactly when some vector `Fin.cons 1 z` is
orthogonal to every row labelled by a member of `B`. -/
theorem not_mspAccepts_iff :
    ¬MspAccepts M ρ B ↔ ∃ z : Fin b → F, ∀ x, ρ x ∈ B → M x ⬝ᵥ Fin.cons 1 z = 0 := by
  refine ⟨fun h => ?_, fun ⟨z, hz⟩ h => ?_⟩
  · -- A linear form `u ↦ y ⬝ᵥ u` vanishing on the rows of `B` and not on `Pi.single 0 1`.
    obtain ⟨φ, hφ, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
    set y := (dotProductEquiv F (Fin (b + 1))).symm φ
    have hy : ∀ u, y ⬝ᵥ u = φ u := fun u => by
      rw [← dotProductEquiv_apply_apply, LinearEquiv.apply_symm_apply]
    have hy₀ : y 0 ≠ 0 := by simpa [← hy] using hφ
    refine ⟨Fin.tail ((y 0)⁻¹ • y), fun x hx => ?_⟩
    have hcons : (Fin.cons 1 (Fin.tail ((y 0)⁻¹ • y)) : Fin (b + 1) → F) = (y 0)⁻¹ • y := by
      conv_rhs => rw [← Fin.cons_self_tail ((y 0)⁻¹ • y)]
      simp [hy₀]
    have hφx : φ (M x) = 0 := by
      have hmem : φ (M x) ∈ (Submodule.span F (M.row '' {x | ρ x ∈ B})).map φ :=
        Submodule.mem_map_of_mem (Submodule.subset_span ⟨x, hx, rfl⟩)
      rwa [hmap, Submodule.mem_bot] at hmem
    rw [hcons, dotProduct_smul, dotProduct_comm, hy, hφx, smul_zero]
  · simpa using h.apply_zero_eq (v := Fin.cons 1 z) (w := 0) fun x hx => by simp [hz x hx]

end Field

/-! ### The scheme of a monotone span program -/

section Scheme

variable [Semiring F] [Finite F] [MeasurableSpace F] [MeasurableSingletonClass F] [Finite ι]
  {M : Matrix ι (Fin (b + 1)) F} {ρ : ι → P}

/-- The secret-sharing scheme of the monotone span program `(M, ρ)`: the random strings are the
vectors `r : Fin b → F` with the uniform law, and for the secret `s` party `j` receives the
entries of `M (s, r)` in the rows labelled by `j`, where `(s, r)` is `Fin.cons s r`. It is an
abbreviation, so that its random strings and its share types are reducibly `Fin b → F` and
`{x // ρ x = j} → F`. -/
noncomputable abbrev mspScheme (M : Matrix ι (Fin (b + 1)) F) (ρ : ι → P) :
    DistributionScheme P F where
  Rand := Fin b → F
  law := uniformOn Set.univ
  Share j := {x // ρ x = j} → F
  share s r _ x := M x.val ⬝ᵥ Fin.cons s r

/-- The law of the random strings of the scheme of a monotone span program is uniform. -/
@[simp]
theorem mspScheme_law : (mspScheme M ρ).law = uniformOn Set.univ :=
  (rfl)

/-- Party `j` receives, in the row `x` labelled by `j`, the product of that row with
`Fin.cons s r`, that is, the entry `x` of `M *ᵥ Fin.cons s r`. -/
theorem mspScheme_share (s : F) (r : Fin b → F) (j : P) (x : {x // ρ x = j}) :
    (mspScheme M ρ).share s r j x = M x ⬝ᵥ Fin.cons s r :=
  (rfl)

/-- The scheme of a monotone span program is correct on every set of parties the program
accepts. -/
theorem isCorrectOn_mspScheme {B : Finset P} (hB : MspAccepts M ρ B) :
    (mspScheme M ρ).IsCorrectOn B := by
  refine DistributionScheme.isCorrectOn_iff_forall_sharesOn_eq.2
    fun s₁ s₂ r₁ r₂ _ _ h => ?_
  simpa using hB.apply_zero_eq (v := Fin.cons s₁ r₁) (w := Fin.cons s₂ r₂) fun x hx => by
    simpa using congrFun (congrFun h ⟨ρ x, hx⟩) ⟨x, rfl⟩

end Scheme

section FieldScheme

variable [Field F] [Finite F] [MeasurableSpace F] [MeasurableSingletonClass F] [Finite ι]
  {M : Matrix ι (Fin (b + 1)) F} {ρ : ι → P} {B T : Finset P}

/-- Over a finite field, the scheme of a monotone span program is perfectly private on every set
of parties the program rejects. -/
theorem isPrivateOn_mspScheme (hT : ¬MspAccepts M ρ T) : (mspScheme M ρ).IsPrivateOn T := by
  obtain ⟨z, hz⟩ := not_mspAccepts_iff.1 hT
  refine DistributionScheme.isPrivateOn_iff.2 fun s₁ s₂ v => ?_
  -- Translating the random string by `(s₂ - s₁) • z` turns the shares of `T` for `s₁` into
  -- those for `s₂`, since `(1, z)` is orthogonal to the rows of `T`.
  have hshift : ∀ r, (mspScheme M ρ).sharesOn T s₂ (r + (s₂ - s₁) • z) =
      (mspScheme M ρ).sharesOn T s₁ r := fun r => by
    funext j ⟨x, hx⟩
    have hxT : ρ x ∈ T := hx ▸ j.property
    have hcons : (Fin.cons s₂ (r + (s₂ - s₁) • z) : Fin (b + 1) → F) =
        Fin.cons s₁ r + (s₂ - s₁) • Fin.cons 1 z := by
      ext k
      refine Fin.cases ?_ (fun k => ?_) k <;> simp
    simp [hcons, dotProduct_add, dotProduct_smul, hz x hxT]
  have hset : {r | (mspScheme M ρ).sharesOn T s₁ r = v} =
      Equiv.addRight ((s₂ - s₁) • z) ⁻¹' {r | (mspScheme M ρ).sharesOn T s₂ r = v} := by
    ext r
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Equiv.coe_addRight, hshift]
  rw [hset, mspScheme_law, (Equiv.measurePreserving_uniformOn_univ (Equiv.addRight _)
    (measurable_of_finite _)).measure_preimage (Set.toFinite _).measurableSet.nullMeasurableSet]

/-- Over a finite field, the scheme of a monotone span program is correct exactly on the sets of
parties the program accepts. -/
theorem isCorrectOn_mspScheme_iff : (mspScheme M ρ).IsCorrectOn B ↔ MspAccepts M ρ B :=
  ⟨fun h => by_contra fun hB => not_subsingleton F
    (DistributionScheme.subsingleton_of_isCorrectOn_of_isPrivateOn h (isPrivateOn_mspScheme hB)),
    isCorrectOn_mspScheme⟩

/-- Over a finite field, the scheme of a monotone span program is perfectly private exactly on the
sets of parties the program rejects. -/
theorem isPrivateOn_mspScheme_iff : (mspScheme M ρ).IsPrivateOn T ↔ ¬MspAccepts M ρ T :=
  ⟨fun h hT => not_subsingleton F
    (DistributionScheme.subsingleton_of_isCorrectOn_of_isPrivateOn (isCorrectOn_mspScheme hT) h),
    isPrivateOn_mspScheme⟩

/-- **The scheme of a monotone span program.** Over a finite field, the scheme of a monotone span
program realizes the family of sets of parties the program accepts. -/
theorem realizes_mspScheme (M : Matrix ι (Fin (b + 1)) F) (ρ : ι → P) :
    (mspScheme M ρ).Realizes {B | MspAccepts M ρ B} :=
  DistributionScheme.realizes_iff.2
    ⟨fun _ hB => isCorrectOn_mspScheme hB, fun _ hT => isPrivateOn_mspScheme hT⟩

end FieldScheme

end TauCeti
