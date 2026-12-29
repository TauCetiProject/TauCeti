/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.ElementaryMaps
public import TauCeti.ModelTheory.SetTheory.Class
public import TauCeti.ModelTheory.SetTheory.LevyHierarchy.Basic
import TauCeti.ModelTheory.Semantics

/-!
# `Σ_n`-elementary maps between structures for the language of set theory

A map `f : M → N` between structures for the language of set theory is `Σ_n`-elementary when a
`Σ_n` formula holds of a tuple in `M` exactly when it holds of the image of the tuple in `N`. This
file defines these maps for a function `f` that is not assumed to be an embedding: a
`Σ_0`-elementary map is automatically injective and preserves and reflects membership.

The basic example is the inclusion of a transitive class in the universe of sets, which is
`Σ_0`-elementary. A `Σ_n`-elementary map also preserves the truth of `Σ_{n+1}` formulas from `M` to
`N`, and that of `Π_{n+1}` formulas from `N` to `M`. The Tarski-Vaught criterion says when it is
`Σ_{n+1}`-elementary: `Π_n` conditions with parameters from `M` which have a solution in `N` must
have one in `M`. By bounding the solution, one deduces that a `Σ_0`-elementary map whose range is
cofinal for membership is `Σ_1`-elementary.

The maps which are `Σ_n`-elementary for all `n` are the elementary embeddings.

## Main declarations

* `FirstOrder.Language.IsSigmaElementary`: the `Σ_n`-elementary maps.
* `FirstOrder.Language.IsSigmaElementary.boundedFormula_realize_iff`,
  `FirstOrder.Language.IsSigmaElementary.boundedFormula_realize_iff_of_isLevyPi`: a
  `Σ_n`-elementary map preserves and reflects the truth of `Σ_n` and `Π_n` formulas in any
  variables.
* `FirstOrder.Language.IsSigmaElementary.realize_of_isLevySigma_succ`,
  `FirstOrder.Language.IsSigmaElementary.realize_of_isLevyPi_succ`: `Σ_{n+1}` formulas go up and
  `Π_{n+1}` formulas go down along a `Σ_n`-elementary map.
* `FirstOrder.Language.isSigmaElementary_zero_of_embedding`,
  `ZFClass.IsTransitive.isSigmaElementary_zero_val`: end extensions, in particular inclusions of
  transitive classes, are `Σ_0`-elementary.
* `FirstOrder.Language.isSigmaElementary_succ_iff`: the Tarski-Vaught criterion.
* `FirstOrder.Language.IsSigmaElementary.one_of_cofinal`: cofinal `Σ_0`-elementary maps are
  `Σ_1`-elementary.
* `FirstOrder.Language.forall_isSigmaElementary_iff_exists_elementaryEmbedding`: a map is
  `Σ_n`-elementary for all `n` exactly when it is an elementary embedding.

## References

* Thomas Jech, *Set Theory*, The Third Millennium Edition, Springer (2003), Chapters 12 and 13.
* Akihiro Kanamori, *The Higher Infinite*, Second Edition, Springer (2003), Sections 0 and 5.
-/

public section

namespace FirstOrder.Language

open BoundedFormula Structure

variable {M N P : Type*} [Language.set.Structure M] [Language.set.Structure N]
  [Language.set.Structure P] {f : M → N} {g : N → P} {n : ℕ}

/-- A map `f : M → N` between structures for the language of set theory is `Σ_n`-elementary when a
`Σ_n` formula in finitely many free variables holds of a tuple in `M` exactly when it holds of its
image in `N`. -/
def IsSigmaElementary (n : ℕ) (f : M → N) : Prop :=
  ∀ (m : ℕ) (φ : Language.set.Formula (Fin m)), IsLevySigma n φ →
    ∀ v : Fin m → M, φ.Realize (f ∘ v) ↔ φ.Realize v

theorem isSigmaElementary_def :
    IsSigmaElementary n f ↔ ∀ (m : ℕ) (φ : Language.set.Formula (Fin m)), IsLevySigma n φ →
      ∀ v : Fin m → M, φ.Realize (f ∘ v) ↔ φ.Realize v :=
  Iff.rfl

/-- The identity map is `Σ_n`-elementary. -/
theorem isSigmaElementary_id : IsSigmaElementary n (id : M → M) :=
  fun _ _ _ _ ↦ Iff.rfl

/-- Finitely many elements of a type can be numbered by an initial segment of `ℕ`. -/
private theorem exists_fin_leftInvOn {β : Type*} (s : Finset β) :
    ∃ (m : ℕ) (g : β → Fin m) (h : Fin m → β), Set.LeftInvOn h g s := by
  classical
  rcases isEmpty_or_nonempty β with _ | ⟨⟨b₀⟩⟩
  · exact ⟨0, isEmptyElim, Fin.elim0, fun b ↦ isEmptyElim b⟩
  · let e := (insert b₀ s).equivFin
    refine ⟨_, fun b ↦ e (if hb : b ∈ insert b₀ s then ⟨b, hb⟩ else ⟨b₀, by simp⟩),
      fun i ↦ e.symm i, fun b hb ↦ ?_⟩
    simp [Finset.mem_coe.1 hb]

/-- Renaming the free variables of a formula by a map which is injective on them does not change its
truth value. -/
private theorem realize_relabel_toFormula {α : Type*} {k m : ℕ} [DecidableEq (α ⊕ Fin k)]
    {φ : Language.set.BoundedFormula α k} {g : α ⊕ Fin k → Fin m} {h : Fin m → α ⊕ Fin k}
    (hgh : Set.LeftInvOn h g φ.toFormula.freeVarFinset) (v : α → M) (xs : Fin k → M) :
    (φ.toFormula.relabel g).Realize (Sum.elim v xs ∘ h) ↔ φ.Realize v xs := by
  have key := φ.realize_toFormula (Sum.elim v xs)
  rw [Sum.elim_comp_inl, Sum.elim_comp_inr] at key
  rw [Formula.realize_relabel, ← key]
  exact realize_congr_freeVarFinset (fun a ha ↦ congrArg (Sum.elim v xs) (hgh ha)) _

namespace IsSigmaElementary

/-- The composite of two `Σ_n`-elementary maps is `Σ_n`-elementary. -/
theorem comp (hg : IsSigmaElementary n g) (hf : IsSigmaElementary n f) :
    IsSigmaElementary n (g ∘ f) := fun m φ hφ v ↦
  (hg m φ hφ (f ∘ v)).trans (hf m φ hφ v)

/-- A `Σ_n`-elementary map is `Σ_m`-elementary for every `m ≤ n`. -/
theorem mono {m : ℕ} (hf : IsSigmaElementary n f) (h : m ≤ n) : IsSigmaElementary m f :=
  fun l φ hφ ↦ hf l φ (hφ.mono h)

section BoundedFormula

variable {α : Type*} {k : ℕ} {φ : Language.set.BoundedFormula α k} {v : α → M} {xs : Fin k → M}

/-- A `Σ_n`-elementary map preserves and reflects the truth of `Σ_n` formulas, in any type of free
variables and with any number of bound positions. -/
theorem boundedFormula_realize_iff (hf : IsSigmaElementary n f) (hφ : φ.IsLevySigma n) :
    φ.Realize (f ∘ v) (f ∘ xs) ↔ φ.Realize v xs := by
  classical
  obtain ⟨m, g, h, hgh⟩ := exists_fin_leftInvOn φ.toFormula.freeVarFinset
  rw [← realize_relabel_toFormula hgh, ← realize_relabel_toFormula hgh, ← Sum.comp_elim,
    Function.comp_assoc]
  exact hf m _ (hφ.toFormula.relabel _) _

/-- A `Σ_n`-elementary map preserves and reflects the truth of `Π_n` formulas, in any type of free
variables and with any number of bound positions. -/
theorem boundedFormula_realize_iff_of_isLevyPi (hf : IsSigmaElementary n f)
    (hφ : φ.IsLevyPi n) : φ.Realize (f ∘ v) (f ∘ xs) ↔ φ.Realize v xs := by
  simpa [not_iff_not] using hf.boundedFormula_realize_iff hφ.pushNot (v := v) (xs := xs)

/-- The truth of `Σ_{n+1}` formulas is preserved by a `Σ_n`-elementary map. -/
theorem boundedFormula_realize_of_isLevySigma_succ (hf : IsSigmaElementary n f) :
    ∀ {k : ℕ} {φ : Language.set.BoundedFormula α k} {xs : Fin k → M}, φ.IsLevySigma (n + 1) →
      φ.Realize v xs → φ.Realize (f ∘ v) (f ∘ xs)
  | _, _, _, .of_pi hφ, h => (hf.boundedFormula_realize_iff_of_isLevyPi hφ).2 h
  | _, _, _, .ex hφ, h => by
    obtain ⟨a, ha⟩ := realize_ex.1 h
    refine realize_ex.2 ⟨f a, ?_⟩
    rw [← Fin.comp_snoc]
    exact hf.boundedFormula_realize_of_isLevySigma_succ hφ ha

/-- The truth of `Π_{n+1}` formulas is reflected by a `Σ_n`-elementary map. -/
theorem boundedFormula_realize_of_isLevyPi_succ (hf : IsSigmaElementary n f)
    (hφ : φ.IsLevyPi (n + 1)) (h : φ.Realize (f ∘ v) (f ∘ xs)) : φ.Realize v xs := by
  by_contra h'
  exact realize_pushNot.1
    (hf.boundedFormula_realize_of_isLevySigma_succ hφ.pushNot (realize_pushNot.2 h')) h

end BoundedFormula

section Formula

variable {α : Type*} {φ : Language.set.Formula α} {v : α → M}

/-- A `Σ_n`-elementary map preserves and reflects the truth of `Σ_n` formulas, in any type of free
variables. -/
theorem realize_iff (hf : IsSigmaElementary n f) (hφ : IsLevySigma n φ) :
    φ.Realize (f ∘ v) ↔ φ.Realize v := by
  rw [Formula.Realize, Formula.Realize, ← hf.boundedFormula_realize_iff hφ,
    Subsingleton.elim (f ∘ default) default]

/-- A `Σ_n`-elementary map preserves and reflects the truth of `Π_n` formulas, in any type of free
variables. -/
theorem realize_iff_of_isLevyPi (hf : IsSigmaElementary n f) (hφ : IsLevyPi n φ) :
    φ.Realize (f ∘ v) ↔ φ.Realize v := by
  rw [Formula.Realize, Formula.Realize, ← hf.boundedFormula_realize_iff_of_isLevyPi hφ,
    Subsingleton.elim (f ∘ default) default]

/-- The truth of `Σ_{n+1}` formulas goes up along a `Σ_n`-elementary map. -/
theorem realize_of_isLevySigma_succ (hf : IsSigmaElementary n f) (hφ : IsLevySigma (n + 1) φ)
    (h : φ.Realize v) : φ.Realize (f ∘ v) := by
  rw [Formula.Realize, ← Subsingleton.elim (f ∘ default) default]
  exact hf.boundedFormula_realize_of_isLevySigma_succ hφ h

/-- The truth of `Π_{n+1}` formulas goes down along a `Σ_n`-elementary map. -/
theorem realize_of_isLevyPi_succ (hf : IsSigmaElementary n f) (hφ : IsLevyPi (n + 1) φ)
    (h : φ.Realize (f ∘ v)) : φ.Realize v := by
  rw [Formula.Realize, ← Subsingleton.elim (f ∘ default) default] at h
  exact hf.boundedFormula_realize_of_isLevyPi_succ hφ h

end Formula

/-- A `Σ_n`-elementary map is injective. -/
theorem injective (hf : IsSigmaElementary n f) : Function.Injective f := by
  intro a b h
  have := (hf.mono n.zero_le).realize_iff (φ := (Term.var 0).equal (Term.var 1))
    (.zero (isDeltaZero_equal _ _)) (v := ![a, b])
  simpa [h] using this

/-- A `Σ_n`-elementary map preserves and reflects membership. -/
theorem relMap_mem_iff (hf : IsSigmaElementary n f) (a b : M) :
    RelMap Language.mem ![f a, f b] ↔ RelMap Language.mem ![a, b] := by
  have := (hf.mono n.zero_le).realize_iff
    (φ := Relations.formula₂ Language.mem (Term.var 0) (Term.var 1))
    (.zero (isDeltaZero_rel _ _)) (v := ![a, b])
  simpa using this

end IsSigmaElementary

/-- A map is `Σ_n`-elementary exactly when it preserves and reflects the truth of `Π_n` formulas. -/
theorem isSigmaElementary_iff_forall_isLevyPi :
    IsSigmaElementary n f ↔ ∀ (m : ℕ) (φ : Language.set.Formula (Fin m)), IsLevyPi n φ →
      ∀ v : Fin m → M, φ.Realize (f ∘ v) ↔ φ.Realize v := by
  refine ⟨fun hf m φ hφ v ↦ hf.realize_iff_of_isLevyPi hφ, fun hf m φ hφ v ↦ ?_⟩
  simpa [Formula.Realize, not_iff_not] using hf m φ.pushNot hφ.pushNot v

/-! ### End extensions -/

/-- An embedding of structures is `Σ_0`-elementary when all members, in the larger structure, of an
element of its range lie in its range. -/
theorem isSigmaElementary_zero_of_embedding {F : Type*} [FunLike F M N] [EmbeddingLike F M N]
    [Language.set.StrongHomClass F M N] (f : F)
    (hf : ∀ (x : M) (y : N), RelMap mem ![y, f x] → y ∈ Set.range f) :
    IsSigmaElementary 0 f := fun m φ hφ v ↦ by
  rw [Formula.Realize, Formula.Realize, ← (isLevySigma_zero_iff.1 hφ).realize_embedding f hf,
    Subsingleton.elim (f ∘ default) default]

/-! ### The Tarski-Vaught criterion -/

/-- **The Tarski-Vaught criterion for `Σ_{n+1}`-elementary maps.** A `Σ_n`-elementary map
`f : M → N` is `Σ_{n+1}`-elementary exactly when every `Π_n` formula with parameters from `M`
which is satisfied by a tuple in `N` is satisfied, in `N`, by the image of a tuple in `M`. -/
theorem isSigmaElementary_succ_iff :
    IsSigmaElementary (n + 1) f ↔ IsSigmaElementary n f ∧
      ∀ (m k : ℕ) (φ : Language.set.BoundedFormula (Fin m) k), φ.IsLevyPi n → ∀ v : Fin m → M,
        (∃ b : Fin k → N, φ.Realize (f ∘ v) b) → ∃ a : Fin k → M, φ.Realize (f ∘ v) (f ∘ a) := by
  refine ⟨fun hf ↦ ⟨hf.mono n.le_succ, fun m k φ hφ v hb ↦ ?_⟩, fun ⟨hf, h⟩ m φ hφ v ↦ ?_⟩
  · obtain ⟨a, ha⟩ := realize_exs.1
      ((hf m φ.exs (IsLevySigma.of_pi hφ).exs v).1 (realize_exs.2 hb))
    exact ⟨a, (hf.boundedFormula_realize_iff_of_isLevyPi (hφ.mono n.le_succ)).2 ha⟩
  · refine ⟨fun hφv ↦ ?_, hf.realize_of_isLevySigma_succ hφ⟩
    obtain ⟨l, ψ, hψ, rfl⟩ := isLevySigma_succ_iff_exists_exs.1 hφ
    obtain ⟨a, ha⟩ := h m l ψ hψ v (realize_exs.1 hφv)
    exact realize_exs.2 ⟨a, (hf.boundedFormula_realize_iff_of_isLevyPi hψ).1 ha⟩

/-- A `Δ₀` formula with parameters from `M` which is satisfied by a tuple in `N` is satisfied by the
image of a tuple in `M`, when every element of `N` is a member of an element of the range. -/
private theorem IsSigmaElementary.exists_realize_comp_of_cofinal (hf : IsSigmaElementary 0 f)
    (hc : ∀ y : N, ∃ x : M, RelMap mem ![y, f x]) :
    ∀ {k : ℕ} {α : Type*} {φ : Language.set.BoundedFormula α k} {v : α → M} {b : Fin k → N},
      φ.IsDeltaZero → φ.Realize (f ∘ v) b → ∃ a : Fin k → M, φ.Realize (f ∘ v) (f ∘ a)
  | 0, _, _, _, b, _, h => ⟨default, by rwa [Subsingleton.elim (f ∘ default) b]⟩
  | k + 1, α, φ, v, b, hφ, h => by
    obtain ⟨x, hx⟩ := hc (b (Fin.last k))
    -- `ψ` says that some member of an extra variable satisfies `φ`.
    let ψ : Language.set.BoundedFormula (α ⊕ Unit) k :=
      (φ.subst fun a ↦ Term.var (Sum.inl a)).exMem (Term.var (Sum.inl (Sum.inr ())))
    have hψ : ψ.IsDeltaZero := (hφ.subst _).exMem _
    have key : ψ.Realize (f ∘ Sum.elim v fun _ ↦ x) (Fin.init b) :=
      realize_exMem.2 ⟨b (Fin.last k), by simpa using hx, by
        simpa [Function.comp_def, realize_subst] using h⟩
    obtain ⟨a, ha⟩ := hf.exists_realize_comp_of_cofinal hc hψ key
    obtain ⟨y, -, hy⟩ := realize_exMem.1
      ((hf.boundedFormula_realize_iff (isLevySigma_zero_iff.2 hψ)).1 ha)
    refine ⟨Fin.snoc a y, (hf.boundedFormula_realize_iff (isLevySigma_zero_iff.2 hφ)).2 ?_⟩
    simpa [realize_subst] using hy

/-- **Cofinal `Σ_0`-elementary maps are `Σ_1`-elementary.** If `f : M → N` is `Σ_0`-elementary and
every element of `N` is a member of `f x` for some `x` in `M`, then `f` is `Σ_1`-elementary. -/
theorem IsSigmaElementary.one_of_cofinal (hf : IsSigmaElementary 0 f)
    (hc : ∀ y : N, ∃ x : M, RelMap mem ![y, f x]) : IsSigmaElementary 1 f :=
  isSigmaElementary_succ_iff.2 ⟨hf, fun _ _ _ hφ _ ⟨_, hb⟩ ↦
    hf.exists_realize_comp_of_cofinal hc (isLevyPi_zero_iff.1 hφ) hb⟩

/-! ### Elementary embeddings -/

/-- An elementary embedding is `Σ_n`-elementary for every `n`. -/
theorem ElementaryEmbedding.isSigmaElementary (f : M ↪ₑ[Language.set] N) (n : ℕ) :
    IsSigmaElementary n f :=
  fun _ φ _ v ↦ f.map_formula φ v

/-- If a `Σ_1`-elementary map has empty domain, then its codomain is empty. -/
theorem IsSigmaElementary.isEmpty_codomain (hf : IsSigmaElementary 1 f) [IsEmpty M] :
    IsEmpty N := by
  by_contra hN
  rw [not_isEmpty_iff] at hN
  have h := hf.realize_iff (φ := (⊤ : Language.set.BoundedFormula Empty 1).ex)
    (IsLevySigma.of_pi (.zero isDeltaZero_top)).ex (v := isEmptyElim)
  simp [Formula.Realize] at h

/-- A map is `Σ_n`-elementary for every `n` exactly when it is an elementary embedding. -/
theorem forall_isSigmaElementary_iff_exists_elementaryEmbedding :
    (∀ n, IsSigmaElementary n f) ↔ ∃ e : M ↪ₑ[Language.set] N, ⇑e = f := by
  refine ⟨fun hf ↦ ⟨⟨f, fun m φ v ↦ ?_⟩, rfl⟩, fun ⟨e, he⟩ n ↦ he ▸ e.isSigmaElementary n⟩
  rcases isEmpty_or_nonempty M with hM | hM
  · have := (hf 1).isEmpty_codomain
    let e : M ≃[Language.set] N :=
      { toEquiv := Equiv.equivOfIsEmpty M N
        map_fun' := fun F ↦ isEmptyElim F
        map_rel' := by
          rintro _ ⟨⟩ x
          exact isEmptyElim (x 0) }
    rw [Subsingleton.elim (f ∘ v) (e ∘ v)]
    exact StrongHomClass.realize_formula e φ
  · have := hM.map f
    obtain ⟨n, hn⟩ := exists_isLevySigma_toPrenex φ
    simpa only [Formula.Realize, realize_toPrenex, Subsingleton.elim (f ∘ default) default] using
      (hf n).boundedFormula_realize_iff hn (v := v) (xs := default)

end FirstOrder.Language

namespace ZFClass

universe u

open FirstOrder Language BoundedFormula

variable {C D : ZFClass.{u}}

/-- The inclusion of a transitive class in the universe of sets is `Σ_0`-elementary. -/
theorem IsTransitive.isSigmaElementary_zero_val (hC : C.IsTransitive) :
    IsSigmaElementary 0 (Subtype.val : C → ZFSet.{u}) :=
  fun _ _ hφ _ ↦ hC.formula_realize_val_comp (isLevySigma_zero_iff.1 hφ)

/-- The inclusion of a transitive class in a larger class is `Σ_0`-elementary. -/
theorem IsTransitive.isSigmaElementary_zero_inclusion (hC : C.IsTransitive) (h : C ⊆ D) :
    IsSigmaElementary 0 (Set.inclusion h : C → D) :=
  fun _ _ hφ _ ↦ hC.formula_realize_inclusion_comp h (isLevySigma_zero_iff.1 hφ)

end ZFClass
