/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.Pi
public import TauCeti.Algebra.AlgebraicGroup.InvariantWord.Comparison
public import TauCeti.GroupTheory.FreeGroup.Substitution.Induction
import TauCeti.Algebra.Algebra.Hom
import TauCeti.GroupTheory.FreeGroup.Basic

/-!
# The universal relations of excursion operators

Let `N` be a group functor on commutative `k`-algebras with an action of a group `Q`, and let
`q : Γ →* Q` be a homomorphism. The invariant word algebra of `q` is a model of the algebra of
excursion operators. Its relations use all words in the entries of a tuple. This file proves that a
short list of relations is sufficient.

An *excursion family* with values in a `k`-algebra `A` consists of algebra homomorphisms `Θₙ` from
the invariant functions on `(N ⋊ Q)ⁿ` to the functions `Γⁿ → A`, for all `n`, such that

* `Θₙ` is linear over the functions on `Qⁿ`, which act on the functions on `Γⁿ` through `q`;
* the family is compatible with the reindexing of the coordinates;
* the family is compatible with the multiplication of the last two coordinates.

These conditions use only the multiplication and the unit of `Γ`, so excursion families are defined
for `Γ` with these two operations. The family of a crossed cocycle is defined for a monoid `Γ`. The
results on words and on the invariant word algebra are for a group `Γ`.

The algebra homomorphisms from the invariant word algebra to a `k`-algebra `A` are in bijection with
the excursion families with values in `A`. For a reductive group `N` with an action
of a finite group `Q` this is Proposition VIII.3.7 of Fargues and Scholze. The proof here uses no
condition on `N`, `Q`, `k` or `Γ`. No continuity is imposed.

An excursion family satisfies the relations for all words, also with inverse letters and with the
empty word. In particular it is compatible with the ordered products over the fibres of a map of
finite ordered sets, which is the form of the relations in the reference.

The reference uses the `Θₙ` with `n ≥ 1` only. This is equivalent: such a family extends uniquely to
`n = 0` (`ExcursionFamily.ofSucc` and `ExcursionFamily.ext_succ`). The condition on `Q` follows from
its case of one variable (`ExcursionFamily.ofSingle`).

## Main definitions

* `TauCeti.InvariantWordAlgebra.ExcursionFamily`: excursion families.
* `TauCeti.InvariantWordAlgebra.ExcursionFamily.ofSingle`,
  `TauCeti.InvariantWordAlgebra.ExcursionFamily.ofSucc`: excursion families from fewer conditions.
* `TauCeti.InvariantWordAlgebra.ExcursionFamily.map`,
  `TauCeti.InvariantWordAlgebra.ExcursionFamily.comap`: change of the coefficients and of the group.
* `TauCeti.InvariantWordAlgebra.ExcursionFamily.ofCocycle`: the family of a crossed cocycle.
* `TauCeti.InvariantWordAlgebra.ExcursionFamily.universal`: the universal family.
* `TauCeti.InvariantWordAlgebra.ExcursionFamily.homEquiv`: the representing bijection.

## Main results

* `TauCeti.InvariantWordAlgebra.ExcursionFamily.toAlgHom_componentFunctions_mul`: the linearity over
  the functions on `Qⁿ`.
* `TauCeti.InvariantWordAlgebra.ExcursionFamily.toAlgHom_substitute`: compatibility with all words.
* `TauCeti.InvariantWordAlgebra.ExcursionFamily.toAlgHom_substitute_prod_filter`: compatibility with
  ordered products over the fibres of a map.
* `TauCeti.InvariantWordAlgebra.ExcursionFamily.exists_map_eq`: a family with values in the range
  of an injective homomorphism of the coefficients comes from the smaller algebra.
* `TauCeti.InvariantWordAlgebra.ExcursionFamily.homEquiv_comp`,
  `TauCeti.InvariantWordAlgebra.ExcursionFamily.homEquiv_comp_map`: naturality of the bijection.
* `TauCeti.InvariantWordAlgebra.ExcursionFamily.instSubsingleton`: for trivial `N`, and `k` small in
  the universe of the coefficient algebras, there is at most one excursion family.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459, Proposition VIII.3.7.
* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), Sections 10 and 11.
-/

public section

noncomputable section

open CategoryTheory

universe u v w a b

namespace TauCeti.InvariantWordAlgebra

variable {k : Type u} [CommRing k] {Q : Type v} [Group Q] {Γ : Type w} [MulOne Γ]
variable (N : CommAlgCat.{a} k ⥤ GrpCat.{b})
variable (φ : ∀ R, Q →* MulAut (N.obj R))
variable (hφ : ∀ ⦃R T : CommAlgCat.{a} k⦄ (a : R ⟶ T) (q : Q) (n : N.obj R),
  N.map a (φ R q n) = φ T q (N.map a n))

/-- An excursion family for `q : Γ →* Q` with values in `A` is a family of algebra homomorphisms
from the invariant functions on `(N ⋊ Q)ⁿ` to the functions `Γⁿ → A`, for all `n`. It has the
prescribed values `g (q ∘ γ)` at the functions `g` of the coordinates in `Q`, and it is compatible
with the reindexing of the coordinates and with the multiplication of the last two coordinates. -/
@[ext]
structure ExcursionFamily (q : Γ →* Q) (A : Type*) [Semiring A] [Algebra k A] where
  /-- The function on `Γⁿ` of an invariant function on `(N ⋊ Q)ⁿ`. -/
  toAlgHom (n : ℕ) : invariants N φ hφ n →ₐ[k] ((Fin n → Γ) → A)
  /-- The values at the functions of the coordinates in `Q`. For an algebra homomorphism this is
  the linearity over these functions: see `toAlgHom_componentFunctions_mul`. -/
  toAlgHom_componentFunctions {n : ℕ} (g : (Fin n → Q) → k) (γ : Fin n → Γ) :
    toAlgHom n (componentFunctions N φ hφ g) γ = algebraMap k A (g (q ∘ γ))
  /-- Compatibility with the reindexing of coordinates. -/
  toAlgHom_reindex {m n : ℕ} (ζ : Fin m → Fin n) (f : invariants N φ hφ m) (γ : Fin n → Γ) :
    toAlgHom n (reindex N φ hφ ζ f) γ = toAlgHom m f (γ ∘ ζ)
  /-- Compatibility with the multiplication of the last two coordinates. -/
  toAlgHom_substitute_mulLast {n : ℕ} (f : invariants N φ hφ (n + 1)) (γ : Fin (n + 2) → Γ) :
    toAlgHom (n + 2) (substitute N φ hφ (FreeGroup.mulLast n) f) γ =
      toAlgHom (n + 1) f (Fin.contractNth (Fin.last n).castSucc (· * ·) γ)

namespace ExcursionFamily

attribute [simp] toAlgHom_componentFunctions toAlgHom_reindex

-- For a group `Γ` the lemma `toAlgHom_substitute` on all words has priority.
attribute [simp low] toAlgHom_substitute_mulLast

variable {N φ hφ} {q : Γ →* Q} {m n : ℕ}

section Semiring

variable {A B D : Type*} [Semiring A] [Algebra k A] [Semiring B] [Algebra k B] [Semiring D]
  [Algebra k D]

/-- Two excursion families are equal when all their values are equal. -/
theorem ext_apply {Θ Θ' : ExcursionFamily N φ hφ q A}
    (h : ∀ n (f : invariants N φ hφ n) (γ : Fin n → Γ), Θ.toAlgHom n f γ = Θ'.toAlgHom n f γ) :
    Θ = Θ' :=
  ExcursionFamily.ext (funext fun n ↦ AlgHom.ext fun f ↦ funext (h n f))

/-- Two excursion families are equal when they agree on tuples of positive length. -/
theorem ext_succ {Θ Θ' : ExcursionFamily N φ hφ q A}
    (h : ∀ n, Θ.toAlgHom (n + 1) = Θ'.toAlgHom (n + 1)) : Θ = Θ' :=
  ext_apply fun n f γ ↦ by
    obtain _ | n := n
    · have e : γ = (fun _ : Fin 1 ↦ (1 : Γ)) ∘ Fin.elim0 := Subsingleton.elim _ _
      rw [e, ← toAlgHom_reindex, ← toAlgHom_reindex, h]
    · rw [h]

/-- **Linearity over the functions on `Qⁿ`.** A function `g` of the coordinates in `Q` acts on the
values at `γ` as the scalar `g (q ∘ γ)`. -/
theorem toAlgHom_componentFunctions_mul (Θ : ExcursionFamily N φ hφ q A) (g : (Fin n → Q) → k)
    (f : invariants N φ hφ n) (γ : Fin n → Γ) :
    Θ.toAlgHom n (componentFunctions N φ hφ g * f) γ = g (q ∘ γ) • Θ.toAlgHom n f γ := by
  rw [map_mul, Pi.mul_apply, toAlgHom_componentFunctions, Algebra.smul_def]

/-- The value of an excursion family at `γ` depends only on the restriction of the invariant
function to the component `q ∘ γ` of `(N ⋊ Q)ⁿ`. -/
theorem toAlgHom_apply_eq_of_forall (Θ : ExcursionFamily N φ hφ q A) {γ : Fin n → Γ}
    {f h : invariants N φ hφ n}
    (e : ∀ R (x : Fin n → (points N φ hφ).obj R), (∀ i, (x i).right = q (γ i)) →
      f.val R x = h.val R x) :
    Θ.toAlgHom n f γ = Θ.toAlgHom n h γ := by
  classical
  have key := congrArg (Θ.toAlgHom n · γ) (componentFunctions_single_mul_eq_of_forall N φ hφ e)
  simpa [toAlgHom_componentFunctions_mul, Function.comp_def] using key

section Group

variable {Γ : Type w} [Group Γ] {q : Γ →* Q}

/-- **An excursion family is compatible with all words.** Its value at the pullback of `f` along the
words `t` is the value of `f` at the words `t` in `γ`. The words can have inverse letters, and they
can be empty. -/
@[simp]
theorem toAlgHom_substitute (Θ : ExcursionFamily N φ hφ q A) (t : Fin m → FreeGroup (Fin n))
    (f : invariants N φ hφ m) (γ : Fin n → Γ) :
    Θ.toAlgHom n (substitute N φ hφ t f) γ = Θ.toAlgHom m f (FreeGroup.lift γ ∘ t) :=
  FreeGroup.apply_pull_eq_of_reindex_of_mulLast (C := fun n ↦ invariants N φ hφ n)
    (fun t f ↦ substitute N φ hφ t f)
    (fun f ↦ by ext R x; rw [substitute_apply, FreeGroup.lift_comp_of])
    (fun s t f ↦ substitute_substitute N φ hφ s t f)
    (fun n f ↦ Θ.toAlgHom n f) (fun ζ f γ ↦ by simp) Θ.toAlgHom_substitute_mulLast t f γ

/-- An excursion family satisfies the word relations of the invariant word algebra. -/
theorem toAlgHom_freeGroupLift_comp_eq (Θ : ExcursionFamily N φ hφ q A) (γ : Fin n → Γ)
    (t : Fin m → FreeGroup (Fin n)) (f : invariants N φ hφ m) (h : invariants N φ hφ n)
    (pull : ∀ R (x : Fin n → (points N φ hφ).obj R), (∀ i, (x i).right = q (γ i)) →
      f.val R (FreeGroup.lift x ∘ t) = h.val R x) :
    Θ.toAlgHom m f (FreeGroup.lift γ ∘ t) = Θ.toAlgHom n h γ := by
  rw [← toAlgHom_substitute]
  exact Θ.toAlgHom_apply_eq_of_forall fun R x hx ↦ (substitute_apply ..).trans (pull R x hx)

/-- **Ordered products over the fibres of a map.** For a map `ζ : Fin m → Fin n`, let `t j` be the
word that is the product of the letters `i` with `ζ i = j`, in increasing order. The value at the
pullback of `f` along `t` is the value of `f` at the tuple of the ordered products of the `γ i`. The
product over an empty fibre is `1`. -/
theorem toAlgHom_substitute_prod_filter (Θ : ExcursionFamily N φ hφ q A) (ζ : Fin m → Fin n)
    (f : invariants N φ hφ n) (γ : Fin m → Γ) :
    Θ.toAlgHom m (substitute N φ hφ
        (fun j ↦ (((List.finRange m).filter (ζ · = j)).map FreeGroup.of).prod) f) γ =
      Θ.toAlgHom n f fun j ↦ (((List.finRange m).filter (ζ · = j)).map γ).prod := by
  rw [toAlgHom_substitute]
  refine congrArg (Θ.toAlgHom n f) (funext fun j ↦ ?_)
  simp [Function.comp_def, map_list_prod]

end Group

/-- For a family that is compatible with reindexing, the condition on the functions of the
coordinates in `Q` follows from the case of one variable and one idempotent. -/
private theorem apply_componentFunctions_of_single [DecidableEq (Fin 1 → Q)]
    (Θ : ∀ n, invariants N φ hφ n →ₐ[k] ((Fin n → Γ) → A))
    (reindex : ∀ {m n : ℕ} (ζ : Fin m → Fin n) (f : invariants N φ hφ m) (γ : Fin n → Γ),
      Θ n (reindex N φ hφ ζ f) γ = Θ m f (γ ∘ ζ))
    (single : ∀ γ : Fin 1 → Γ, Θ 1 (componentFunctions N φ hφ (Pi.single (q ∘ γ) 1)) γ = 1)
    (g : (Fin n → Q) → k) (γ : Fin n → Γ) :
    Θ n (componentFunctions N φ hφ g) γ = algebraMap k A (g (q ∘ γ)) := by
  -- The idempotent of the component `q ∘ γ` is the product of the idempotents of its entries.
  let c (i : Fin n) : Fin 1 → Fin n := fun _ ↦ i
  let e : (Fin n → Q) → k := ∏ i, fun s ↦ (Pi.single (q ∘ γ ∘ c i) 1 : (Fin 1 → Q) → k) (s ∘ c i)
  have he : Θ n (componentFunctions N φ hφ e) γ = 1 := by
    let p : ((Fin n → Q) → k) →ₐ[k] A :=
      (Pi.evalAlgHom k _ γ).comp ((Θ n).comp (componentFunctions N φ hφ))
    refine (MonoidHom.mker p).prod_mem fun i _ ↦ MonoidHom.mem_mker.mpr ?_
    have h := single (γ ∘ c i)
    rw [← reindex (c i), reindex_componentFunctions] at h
    simpa only [p, AlgHom.comp_apply, Pi.evalAlgHom_apply] using h
  have hg : g * e = algebraMap k _ (g (q ∘ γ)) * e := by
    funext s
    by_cases hs : s = q ∘ γ
    · simp [hs]
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hs
      have : e s = 0 := by
        simp only [e, Finset.prod_apply]
        exact Finset.prod_eq_zero (Finset.mem_univ i)
          (Pi.single_eq_of_ne (fun h ↦ hi (congrFun h 0)) _)
      simp [this]
  simpa [he] using congrArg (Θ n · γ) (congrArg (componentFunctions N φ hφ) hg)

/-- **The one-variable form of the condition on `Q`.** A family of algebra homomorphisms that is
compatible with the reindexing of the coordinates and with the multiplication of the last two
coordinates is an excursion family if, for each `γ` in `Γ`, the value at `γ` of the idempotent of
the component `q γ` of `N ⋊ Q` is `1`. -/
def ofSingle [DecidableEq (Fin 1 → Q)]
    (Θ : ∀ n, invariants N φ hφ n →ₐ[k] ((Fin n → Γ) → A))
    (reindex : ∀ {m n : ℕ} (ζ : Fin m → Fin n) (f : invariants N φ hφ m) (γ : Fin n → Γ),
      Θ n (reindex N φ hφ ζ f) γ = Θ m f (γ ∘ ζ))
    (mulLast : ∀ {n : ℕ} (f : invariants N φ hφ (n + 1)) (γ : Fin (n + 2) → Γ),
      Θ (n + 2) (substitute N φ hφ (FreeGroup.mulLast n) f) γ =
        Θ (n + 1) f (Fin.contractNth (Fin.last n).castSucc (· * ·) γ))
    (single : ∀ γ : Fin 1 → Γ, Θ 1 (componentFunctions N φ hφ (Pi.single (q ∘ γ) 1)) γ = 1) :
    ExcursionFamily N φ hφ q A where
  toAlgHom := Θ
  toAlgHom_componentFunctions := apply_componentFunctions_of_single Θ reindex single
  toAlgHom_reindex := reindex
  toAlgHom_substitute_mulLast := mulLast

@[simp]
theorem ofSingle_toAlgHom [DecidableEq (Fin 1 → Q)]
    (Θ : ∀ n, invariants N φ hφ n →ₐ[k] ((Fin n → Γ) → A)) (reindex) (mulLast) (single) :
    (ofSingle (q := q) Θ reindex mulLast single).toAlgHom = Θ :=
  (rfl)

omit [MulOne Γ] in
/-- The value of a family for tuples of positive length at an invariant function of
no variables does not depend on the tuple or its length. -/
private theorem apply_reindex_elim0_eq
    (Θ : ∀ n, invariants N φ hφ (n + 1) →ₐ[k] ((Fin (n + 1) → Γ) → A))
    (reindex : ∀ {m n : ℕ} (ζ : Fin (m + 1) → Fin (n + 1)) (f : invariants N φ hφ (m + 1))
      (γ : Fin (n + 1) → Γ), Θ n (reindex N φ hφ ζ f) γ = Θ m f (γ ∘ ζ))
    (f : invariants N φ hφ 0) (γ : Fin (m + 1) → Γ) (δ : Fin (n + 1) → Γ) :
    Θ m (InvariantWordAlgebra.reindex N φ hφ Fin.elim0 f) γ =
      Θ n (InvariantWordAlgebra.reindex N φ hφ Fin.elim0 f) δ := by
  -- Both sides are the value at the concatenation of `γ` and `δ`.
  have key {l l' : ℕ} (ζ : Fin (l + 1) → Fin (l' + 1)) (ε : Fin (l' + 1) → Γ) :
      Θ l (InvariantWordAlgebra.reindex N φ hφ Fin.elim0 f) (ε ∘ ζ) =
        Θ l' (InvariantWordAlgebra.reindex N φ hφ Fin.elim0 f) ε := by
    rw [← reindex, reindex_reindex, Subsingleton.elim (ζ ∘ Fin.elim0) Fin.elim0]
  let ε : Fin (m + 1 + n + 1) → Γ := Fin.append (m := m + 1) (n := n + 1) γ δ
  have hγ : ε ∘ Fin.castAdd (n + 1) = γ := funext (Fin.append_left γ δ)
  have hδ : ε ∘ Fin.natAdd (m + 1) = δ := funext (Fin.append_right γ δ)
  rw [← hγ, ← hδ]
  exact (key (l' := m + 1 + n) (Fin.castAdd (n + 1)) ε).trans
    (key (l' := m + 1 + n) (Fin.natAdd (m + 1)) ε).symm

/-- **Families for tuples of positive length.** A family of algebra homomorphisms `Θₙ` for `n ≥ 1`
that satisfies the conditions of an excursion family for tuples of positive length extends to an
excursion family. The extension is unique (`ext_succ`). -/
def ofSucc (Θ : ∀ n, invariants N φ hφ (n + 1) →ₐ[k] ((Fin (n + 1) → Γ) → A))
    (component : ∀ {n : ℕ} (g : (Fin (n + 1) → Q) → k) (γ : Fin (n + 1) → Γ),
      Θ n (componentFunctions N φ hφ g) γ = algebraMap k A (g (q ∘ γ)))
    (reindex : ∀ {m n : ℕ} (ζ : Fin (m + 1) → Fin (n + 1)) (f : invariants N φ hφ (m + 1))
      (γ : Fin (n + 1) → Γ), Θ n (reindex N φ hφ ζ f) γ = Θ m f (γ ∘ ζ))
    (mulLast : ∀ {n : ℕ} (f : invariants N φ hφ (n + 1)) (γ : Fin (n + 2) → Γ),
      Θ (n + 1) (substitute N φ hφ (FreeGroup.mulLast n) f) γ =
        Θ n f (Fin.contractNth (Fin.last n).castSucc (· * ·) γ)) :
    ExcursionFamily N φ hφ q A where
  toAlgHom
    | 0 => AlgHom.pi fun _ ↦ (Pi.evalAlgHom k _ 1).comp
        ((Θ 0).comp (InvariantWordAlgebra.reindex N φ hφ Fin.elim0))
    | n + 1 => Θ n
  toAlgHom_componentFunctions {n} g γ := by
    obtain _ | n := n
    · simp only [AlgHom.pi_apply, AlgHom.comp_apply, Pi.evalAlgHom_apply,
        reindex_componentFunctions, component]
      -- There is only one tuple of length `0`.
      exact congrArg (fun s ↦ algebraMap k A (g s)) (Subsingleton.elim _ _)
    · exact component g γ
  toAlgHom_reindex {m n} ζ f γ := by
    obtain _ | m := m <;> obtain _ | n := n
    · simp only [AlgHom.pi_apply, AlgHom.comp_apply, Pi.evalAlgHom_apply, reindex_reindex]
      rw [Subsingleton.elim (Fin.elim0 ∘ ζ) Fin.elim0]
    · simp only [AlgHom.pi_apply, AlgHom.comp_apply, Pi.evalAlgHom_apply]
      rw [Subsingleton.elim ζ Fin.elim0]
      exact apply_reindex_elim0_eq Θ reindex f γ 1
    · exact (ζ 0).elim0
    · exact reindex ζ f γ
  toAlgHom_substitute_mulLast := mulLast

@[simp]
theorem ofSucc_toAlgHom_succ
    (Θ : ∀ n, invariants N φ hφ (n + 1) →ₐ[k] ((Fin (n + 1) → Γ) → A))
    (component) (reindex) (mulLast) (n : ℕ) :
    (ofSucc (q := q) Θ component reindex mulLast).toAlgHom (n + 1) = Θ n :=
  (rfl)

/-- The value for the empty tuple of the extension is the value of `Θ₁` at the pullback to one
variable. -/
@[simp]
theorem ofSucc_toAlgHom_zero_apply
    (Θ : ∀ n, invariants N φ hφ (n + 1) →ₐ[k] ((Fin (n + 1) → Γ) → A))
    (component) (reindex) (mulLast) (f : invariants N φ hφ 0) (γ : Fin 0 → Γ) :
    (ofSucc (q := q) Θ component reindex mulLast).toAlgHom 0 f γ =
      Θ 0 (InvariantWordAlgebra.reindex N φ hφ Fin.elim0 f) 1 :=
  (rfl)

/-- Change of the coefficients of an excursion family. -/
def map (ψ : A →ₐ[k] B) (Θ : ExcursionFamily N φ hφ q A) : ExcursionFamily N φ hφ q B where
  toAlgHom n := (ψ.compLeft (Fin n → Γ)).comp (Θ.toAlgHom n)
  toAlgHom_componentFunctions g γ := by simp
  toAlgHom_reindex ζ f γ := by simp
  toAlgHom_substitute_mulLast f γ := by simp

@[simp]
theorem map_apply (ψ : A →ₐ[k] B) (Θ : ExcursionFamily N φ hφ q A) (f : invariants N φ hφ n)
    (γ : Fin n → Γ) : (Θ.map ψ).toAlgHom n f γ = ψ (Θ.toAlgHom n f γ) :=
  (rfl)

@[simp]
theorem map_id (Θ : ExcursionFamily N φ hφ q A) : Θ.map (AlgHom.id k A) = Θ :=
  ext_apply fun _ f γ ↦ by simp

@[simp]
theorem map_map (ψ' : B →ₐ[k] D) (ψ : A →ₐ[k] B) (Θ : ExcursionFamily N φ hφ q A) :
    (Θ.map ψ).map ψ' = Θ.map (ψ'.comp ψ) :=
  ext_apply fun _ f γ ↦ by simp

/-- An injective homomorphism of the coefficients is injective on excursion families. -/
theorem map_injective {ψ : A →ₐ[k] B} (hψ : Function.Injective ψ) :
    Function.Injective (map ψ : ExcursionFamily N φ hφ q A → ExcursionFamily N φ hφ q B) :=
  fun Θ Θ' h ↦ ext_apply fun n f γ ↦ hψ <| by rw [← map_apply, h, map_apply]

/-- An excursion family with all its values in the range of an injective homomorphism `ψ` of the
coefficients is the image of an excursion family under `ψ`. -/
theorem exists_map_eq {ψ : A →ₐ[k] B} (hψ : Function.Injective ψ) (Θ : ExcursionFamily N φ hφ q B)
    (h : ∀ n (f : invariants N φ hφ n) (γ : Fin n → Γ), Θ.toAlgHom n f γ ∈ ψ.range) :
    ∃ Θ' : ExcursionFamily N φ hφ q A, Θ'.map ψ = Θ := by
  have hlift (n : ℕ) (γ : Fin n → Γ) : ∃ χ : invariants N φ hφ n →ₐ[k] A,
      ψ.comp χ = (Pi.evalAlgHom k _ γ).comp (Θ.toAlgHom n) :=
    (AlgHom.range_comp_left_of_injective ψ hψ).ge fun f ↦ h n f γ
  choose Ψ hΨ' using hlift
  have hΨ (n : ℕ) (f : invariants N φ hφ n) (γ : Fin n → Γ) : ψ (Ψ n γ f) = Θ.toAlgHom n f γ :=
    DFunLike.congr_fun (hΨ' n γ) f
  exact ⟨{
    toAlgHom n := AlgHom.pi (Ψ n)
    toAlgHom_componentFunctions g γ := hψ (by simp [hΨ])
    toAlgHom_reindex ζ f γ := hψ (by simp [hΨ])
    toAlgHom_substitute_mulLast f γ := hψ (by simp [hΨ]) }, ext_apply hΨ⟩

section Comap

variable {Γ' Γ'' : Type*} [MulOne Γ'] [MulOne Γ''] {q' : Γ' →* Q} {q'' : Γ'' →* Q}

/-- Restriction of an excursion family along a homomorphism `g : Γ →* Γ'` over `Q`. -/
def comap (g : Γ →* Γ') (hg : q'.comp g = q) (Θ : ExcursionFamily N φ hφ q' A) :
    ExcursionFamily N φ hφ q A where
  toAlgHom n := (TauCeti.AlgHom.funLeft k (fun _ : Fin n → Γ' ↦ A)
    (fun γ : Fin n → Γ ↦ g ∘ γ)).comp (Θ.toAlgHom n)
  toAlgHom_componentFunctions h γ := by simp [← hg, Function.comp_assoc]
  toAlgHom_reindex ζ f γ := by simp [Function.comp_assoc]
  toAlgHom_substitute_mulLast f γ := by
    simp [Fin.comp_contractNth (· * ·) (· * ·) (_root_.map_mul g)]

@[simp]
theorem comap_apply (g : Γ →* Γ') (hg : q'.comp g = q) (Θ : ExcursionFamily N φ hφ q' A)
    (f : invariants N φ hφ n) (γ : Fin n → Γ) :
    (Θ.comap g hg).toAlgHom n f γ = Θ.toAlgHom n f (g ∘ γ) := by
  simp [comap]

@[simp]
theorem comap_id (Θ : ExcursionFamily N φ hφ q A) :
    Θ.comap (MonoidHom.id Γ) (MonoidHom.comp_id q) = Θ :=
  ext_apply fun _ f γ ↦ by simp

@[simp]
theorem comap_comap (g : Γ →* Γ') (hg : q'.comp g = q) (g' : Γ' →* Γ'') (hg' : q''.comp g' = q')
    (Θ : ExcursionFamily N φ hφ q'' A) :
    (Θ.comap g' hg').comap g hg =
      Θ.comap (g'.comp g) (by rw [← MonoidHom.comp_assoc, hg', hg]) :=
  ext_apply fun _ f γ ↦ by simp [Function.comp_assoc]

/-- Restriction commutes with the change of coefficients. -/
theorem map_comap (ψ : A →ₐ[k] B) (g : Γ →* Γ') (hg : q'.comp g = q)
    (Θ : ExcursionFamily N φ hφ q' A) : (Θ.comap g hg).map ψ = (Θ.map ψ).comap g hg :=
  ext_apply fun _ f γ ↦ by simp

end Comap

end Semiring

section Universal

variable (N φ hφ) {Γ : Type w} [Group Γ] (q : Γ →* Q)

/-- The universal excursion family. Its value at an invariant function and a tuple in `Γ` is the
class of this function at this tuple in the invariant word algebra. -/
def universal : ExcursionFamily N φ hφ q (InvariantWordAlgebra N φ hφ q) where
  toAlgHom _ := AlgHom.pi fun γ ↦ ι N φ hφ q γ
  toAlgHom_componentFunctions g γ := by simp
  toAlgHom_reindex ζ f γ := by simp
  toAlgHom_substitute_mulLast f γ := by simp [FreeGroup.lift_comp_mulLast]

@[simp]
theorem universal_apply (f : invariants N φ hφ n) (γ : Fin n → Γ) :
    (universal N φ hφ q).toAlgHom n f γ = ι N φ hφ q γ f :=
  (rfl)

end Universal

section HomEquiv

variable {Γ : Type w} [Group Γ] {q : Γ →* Q}
variable {A B : Type*} [Semiring A] [Algebra k A] [Semiring B] [Algebra k B]

/-- The homomorphism from the invariant word algebra that an excursion family induces. -/
private def desc (Θ : ExcursionFamily N φ hφ q A) : InvariantWordAlgebra N φ hφ q →ₐ[k] A :=
  lift q (fun {n} γ ↦ (Pi.evalAlgHom k _ γ).comp (Θ.toAlgHom n)) Θ.toAlgHom_freeGroupLift_comp_eq

private theorem desc_ι (Θ : ExcursionFamily N φ hφ q A) (γ : Fin n → Γ)
    (f : invariants N φ hφ n) : desc Θ (ι N φ hφ q γ f) = Θ.toAlgHom n f γ :=
  lift_ι (fun {n} γ ↦ (Pi.evalAlgHom k _ γ).comp (Θ.toAlgHom n))
    Θ.toAlgHom_freeGroupLift_comp_eq γ f

/-- **The universal excursion relations.** For each `k`-algebra `A`, the algebra homomorphisms from
the invariant word algebra of `q : Γ →* Q` to `A` are in bijection with the excursion families for
`q` with values in `A`. A homomorphism `ψ` gives the image of the universal family under `ψ`. The
algebra `A` does not have to be commutative, because the values of an excursion family commute. -/
def homEquiv : (InvariantWordAlgebra N φ hφ q →ₐ[k] A) ≃ ExcursionFamily N φ hφ q A where
  toFun ψ := (universal N φ hφ q).map ψ
  invFun := desc
  left_inv ψ := hom_ext fun γ f ↦ by rw [desc_ι, map_apply, universal_apply]
  right_inv Θ := ext_apply fun _ f γ ↦ by rw [map_apply, universal_apply, desc_ι]

/-- The excursion family of a homomorphism `ψ` is the image of the universal one under `ψ`. -/
theorem homEquiv_apply (ψ : InvariantWordAlgebra N φ hφ q →ₐ[k] A) :
    homEquiv ψ = (universal N φ hφ q).map ψ :=
  (rfl)

/-- The values of the excursion family of `ψ` are the values of `ψ` at the generator classes. -/
@[simp]
theorem homEquiv_toAlgHom_apply (ψ : InvariantWordAlgebra N φ hφ q →ₐ[k] A)
    (f : invariants N φ hφ n) (γ : Fin n → Γ) :
    (homEquiv ψ).toAlgHom n f γ = ψ (ι N φ hφ q γ f) := by
  rw [homEquiv_apply, map_apply, universal_apply]

/-- The homomorphism of `Θ` sends the class of `f` at `γ` to the value of `Θ`. -/
@[simp]
theorem homEquiv_symm_ι (Θ : ExcursionFamily N φ hφ q A) (γ : Fin n → Γ)
    (f : invariants N φ hφ n) : homEquiv.symm Θ (ι N φ hφ q γ f) = Θ.toAlgHom n f γ :=
  desc_ι Θ γ f

/-- The identity of the invariant word algebra corresponds to the universal family. -/
@[simp]
theorem homEquiv_id :
    homEquiv (AlgHom.id k (InvariantWordAlgebra N φ hφ q)) = universal N φ hφ q := by
  rw [homEquiv_apply, map_id]

/-- The representing bijection is natural in the coefficient algebra. -/
@[simp]
theorem homEquiv_comp (χ : A →ₐ[k] B) (ψ : InvariantWordAlgebra N φ hφ q →ₐ[k] A) :
    homEquiv (χ.comp ψ) = (homEquiv ψ).map χ := by
  rw [homEquiv_apply, homEquiv_apply, map_map]

/-- The inverse of the representing bijection is natural in the coefficient algebra. -/
@[simp]
theorem homEquiv_symm_map (χ : A →ₐ[k] B) (Θ : ExcursionFamily N φ hφ q A) :
    homEquiv.symm (Θ.map χ) = χ.comp (homEquiv.symm Θ) := by
  rw [Equiv.symm_apply_eq, homEquiv_comp, Equiv.apply_symm_apply]

section Comap

variable {Γ' : Type*} [Group Γ'] {q' : Γ' →* Q}

/-- The representing bijection is natural in the group: the composite with the homomorphism of word
algebras that `g : Γ →* Γ'` induces corresponds to the restriction along `g`. -/
theorem homEquiv_comp_map (g : Γ →* Γ') (hg : q'.comp g = q)
    (ψ : InvariantWordAlgebra N φ hφ q' →ₐ[k] A) :
    homEquiv (ψ.comp (InvariantWordAlgebra.map N φ hφ g hg)) = (homEquiv ψ).comap g hg :=
  ext_apply fun _ f γ ↦ by simp

/-- The homomorphism of word algebras that `g : Γ →* Γ'` induces corresponds to the restriction of
the universal family of `Γ'` along `g`. -/
@[simp]
theorem homEquiv_invariantWordAlgebraMap (g : Γ →* Γ') (hg : q'.comp g = q) :
    homEquiv (InvariantWordAlgebra.map N φ hφ g hg) = (universal N φ hφ q').comap g hg :=
  ext_apply fun _ f γ ↦ by simp

/-- The inverse of the representing bijection is natural in the group. -/
@[simp]
theorem homEquiv_symm_comap (g : Γ →* Γ') (hg : q'.comp g = q)
    (Θ : ExcursionFamily N φ hφ q' A) :
    homEquiv.symm (Θ.comap g hg) =
      (homEquiv.symm Θ).comp (InvariantWordAlgebra.map N φ hφ g hg) := by
  rw [Equiv.symm_apply_eq, homEquiv_comp_map, Equiv.apply_symm_apply]

end Comap

end HomEquiv

section Cocycle

variable {Γ : Type w} [Monoid Γ] {q : Γ →* Q}
variable {R S : CommAlgCat.{a} k}

/-- The excursion family of a crossed cocycle `c` with values in `N(R)`. The value of `f` at `γ` is
the value of `f` at the tuple of the elements `(c (γ i), q (γ i))` of `N(R) ⋊ Q`. -/
def ofCocycle (c : CrossedCocycle ((φ R).comp q)) : ExcursionFamily N φ hφ q R where
  toAlgHom n := AlgHom.pi fun γ ↦
    ((Pi.evalAlgHom k (fun _ : Fin n → (points N φ hφ).obj R ↦ (R : Type _))
      (c.toSemidirectHom ∘ γ)).comp (Pi.evalAlgHom k _ R)).comp (invariants N φ hφ n).val
  toAlgHom_componentFunctions g γ := (componentFunctions_apply N φ hφ g R _).trans <|
    congrArg (fun s ↦ algebraMap k R (g s)) (funext fun i ↦ c.right_toSemidirectHom (γ i))
  toAlgHom_reindex ζ f _ := reindex_apply N φ hφ ζ f R _
  toAlgHom_substitute_mulLast f γ := (substitute_apply N φ hφ _ f R _).trans <|
    congrArg (f.val R) <| (FreeGroup.lift_comp_mulLast _).trans
      (Fin.comp_contractNth (· * ·) (· * ·) (_root_.map_mul c.toSemidirectHom) _ γ).symm

@[simp]
theorem ofCocycle_apply (c : CrossedCocycle ((φ R).comp q)) (f : invariants N φ hφ n)
    (γ : Fin n → Γ) :
    (ofCocycle (hφ := hφ) c).toAlgHom n f γ = f.val R (c.toSemidirectHom ∘ γ) :=
  (rfl)

/-- Gauge equivalent crossed cocycles have the same excursion family. -/
@[simp]
theorem ofCocycle_smul (g : N.obj R) (c : CrossedCocycle ((φ R).comp q)) :
    ofCocycle (hφ := hφ) (g • c) = ofCocycle c :=
  ext_apply fun _ f γ ↦ by
    rw [ofCocycle_apply, ofCocycle_apply]
    exact (congrArg (f.val R) (funext fun i ↦ c.toSemidirectHom_smul g (γ i))).trans
      ((mem_invariants.mp f.property).2 R g _)

/-- Change of coefficients of the excursion family of a crossed cocycle. -/
@[simp]
theorem ofCocycle_map (f : R ⟶ S) (c : CrossedCocycle ((φ R).comp q)) :
    ofCocycle (hφ := hφ) (c.map (N.map f).hom fun γ n ↦ hφ f (q γ) n) =
      (ofCocycle c).map f.hom :=
  ext_apply fun _ h γ ↦ by
    rw [map_apply, ofCocycle_apply, ofCocycle_apply, (mem_invariants.mp h.property).1 f]
    have e (δ : Γ) : (c.map (N.map f).hom fun γ n ↦ hφ f (q γ) n).toSemidirectHom δ =
        (points N φ hφ).map f (c.toSemidirectHom δ) :=
      SemidirectProduct.ext (by simp) (by simp)
    exact congrArg (h.val S) (funext fun i ↦ e (γ i))

/-- Restriction of the excursion family of a crossed cocycle. -/
@[simp]
theorem comap_ofCocycle {Γ' : Type*} [Monoid Γ'] {q' : Γ' →* Q} (g : Γ →* Γ')
    (hg : q'.comp g = q) (c : CrossedCocycle ((φ R).comp q')) :
    (ofCocycle (hφ := hφ) c).comap g hg =
      ofCocycle (c.comapOfEq g (by rw [MonoidHom.comp_assoc, hg])) :=
  ext_apply fun _ f γ ↦ by
    rw [comap_apply, ofCocycle_apply, ofCocycle_apply]
    have e (δ : Γ) : c.toSemidirectHom (g δ) =
        (c.comapOfEq g (by rw [MonoidHom.comp_assoc, hg])).toSemidirectHom δ :=
      SemidirectProduct.ext (by simp) (by simp [← hg])
    exact congrArg (f.val R) (funext fun i ↦ e (γ i))

/-- The homomorphism of the excursion family of `c` is the evaluation at `c`. -/
@[simp]
theorem homEquiv_symm_ofCocycle {Γ : Type w} [Group Γ] {q : Γ →* Q}
    (c : CrossedCocycle ((φ R).comp q)) :
    homEquiv.symm (ofCocycle (hφ := hφ) c) = evalCocycle c :=
  hom_ext fun γ f ↦ by rw [homEquiv_symm_ι, ofCocycle_apply, evalCocycle_ι]

end Cocycle

end ExcursionFamily

section Trivial

variable {N φ hφ} {q : Γ →* Q} [∀ R, Subsingleton (N.obj R)] [Small.{a} k]

/-- If `N` is trivial and `k` is small in the universe of the coefficient algebras, there is at most
one excursion family: its values are given by the functions on `Qⁿ`. -/
instance ExcursionFamily.instSubsingleton {A : Type*} [Semiring A] [Algebra k A] :
    Subsingleton (ExcursionFamily N φ hφ q A) where
  allEq Θ Θ' := ExcursionFamily.ext_apply fun _ f γ ↦ by
    obtain ⟨g, rfl⟩ := componentFunctions_surjective_of_subsingleton f
    simp

end Trivial

end TauCeti.InvariantWordAlgebra
