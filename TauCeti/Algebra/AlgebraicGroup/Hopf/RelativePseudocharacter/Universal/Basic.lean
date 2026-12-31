/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import TauCeti.Algebra.AlgebraicGroup.Hopf.RelativePseudocharacter.Basic
import TauCeti.Algebra.MvPolynomial.AevalOfCommute
import TauCeti.RingTheory.Ideal.Maps

/-!
# The universal algebra of relative pseudocharacters

Let `H` be an affine group over a commutative ring `O` with the coordinate algebra `C`, let `N → H`
be a homomorphism of affine groups with the map `r : C → O[N]` on coordinate algebras, and let `Γ`
be a type with a multiplication. This file constructs the commutative `O`-algebra that represents
the relative pseudocharacters of `Γ` for conjugation by `N`: for each `O`-algebra `A`, the
homomorphisms from this algebra to `A` are in bijection with the relative pseudocharacters with
values in `A`, naturally in `A`, in `Γ` and in the algebras of invariant functions.

The algebra has one generator for each tuple `γ` in `Γⁿ` and each function in `O[Hⁿ]^N`. The
relations are the conditions in the definition of a relative pseudocharacter. Two generators can be
written with one common tuple, so each element of the algebra is a value of the universal relative
pseudocharacter.

For `N = H⁰` this is the universal ring of the pseudocharacters of Quast for a generalized reductive
group `H`. No reductivity, finiteness or continuity is imposed.

## Main declarations

* `TauCeti.HopfAlgebra.RelativePseudocharacter.UniversalAlgebra`: the representing algebra.
* `TauCeti.HopfAlgebra.RelativePseudocharacter.universal`: the universal relative pseudocharacter.
* `TauCeti.HopfAlgebra.RelativePseudocharacter.exists_universal_eq`: each element of the algebra is
  a value of the universal relative pseudocharacter.
* `TauCeti.HopfAlgebra.RelativePseudocharacter.homEquiv`: the representing bijection.
* `TauCeti.HopfAlgebra.RelativePseudocharacter.UniversalAlgebra.map`: functoriality in `Γ`.
* `TauCeti.HopfAlgebra.RelativePseudocharacter.UniversalAlgebra.restrict`: functoriality in the
  algebras of invariant functions.

## References

* J. Quast, *Deformations of G-valued pseudocharacters*,
  <https://www.julianquast.de/files/Deformations_of_G-valued_Pseudocharacters.pdf>,
  Definition 3.1 and Theorem 3.20.
* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), Section 11.
-/

public section

noncomputable section

open MvPolynomial

namespace TauCeti.HopfAlgebra.RelativePseudocharacter

universe u v w

variable {O : Type u} {C : Type v} {N : Type w} [CommRing O] [CommSemiring C] [HopfAlgebra O C]
  [CommSemiring N] [Bialgebra O N]

/-! ### The presentation -/

section Presentation

variable (r : C →ₐc[O] N) (Γ : Type*)

namespace UniversalAlgebra

/-- The index type of the generators: a tuple in `Γ` together with an invariant function on tuples
of that length. It is an implementation detail of
`TauCeti.HopfAlgebra.RelativePseudocharacter.UniversalAlgebra`. Its body is exposed because the
compiler needs it for that definition. -/
abbrev Generator : Type _ := Σ n : ℕ, (Fin n → Γ) × r.tupleInvariantsAlong (Fin n)

variable [Mul Γ]

/-- The conditions in the definition of a relative pseudocharacter, as relations between the
generators. -/
private inductive Relation : MvPolynomial (Generator r Γ) O → Prop
  | scalar {n : ℕ} (γ : Fin n → Γ) (a : O) :
      Relation (X ⟨n, γ, algebraMap O _ a⟩ - MvPolynomial.C a)
  | add {n : ℕ} (γ : Fin n → Γ) (f g : r.tupleInvariantsAlong (Fin n)) :
      Relation (X ⟨n, γ, f + g⟩ - (X ⟨n, γ, f⟩ + X ⟨n, γ, g⟩))
  | mul {n : ℕ} (γ : Fin n → Γ) (f g : r.tupleInvariantsAlong (Fin n)) :
      Relation (X ⟨n, γ, f * g⟩ - X ⟨n, γ, f⟩ * X ⟨n, γ, g⟩)
  | reindex {m n : ℕ} (ζ : Fin m → Fin n) (γ : Fin n → Γ) (f : r.tupleInvariantsAlong (Fin m)) :
      Relation (X ⟨n, γ, reindexInvariants ζ f⟩ - X ⟨m, γ ∘ ζ, f⟩)
  | merge {n : ℕ} (γ : Fin (n + 2) → Γ) (f : r.tupleInvariantsAlong (Fin (n + 1))) :
      Relation (X ⟨n + 2, γ, mergeInvariants f⟩ -
        X ⟨n + 1, Fin.contractNth (Fin.last n).castSucc (· * ·) γ, f⟩)

/-- The ideal that the relations generate. It is an implementation detail of
`TauCeti.HopfAlgebra.RelativePseudocharacter.UniversalAlgebra`. -/
def relIdeal : Ideal (MvPolynomial (Generator r Γ) O) :=
  Ideal.span {p | Relation r Γ p}

end UniversalAlgebra

variable [Mul Γ]

/-- The algebra that represents the relative pseudocharacters of `Γ` for conjugation by `N`
(`homEquiv`): the polynomial algebra on the values of a relative pseudocharacter modulo the
conditions in the definition. The definition and its ring and algebra structures are exposed, so
that for `O = ℤ` the algebra structure agrees by definition with the one of a ring over `ℤ`. Use
`universal`, `exists_universal_eq` and `homEquiv` in place of the presentation. -/
@[expose] def UniversalAlgebra : Type _ :=
  MvPolynomial (UniversalAlgebra.Generator r Γ) O ⧸ UniversalAlgebra.relIdeal r Γ

instance : CommRing (UniversalAlgebra r Γ) :=
  inferInstanceAs (CommRing (MvPolynomial (UniversalAlgebra.Generator r Γ) O ⧸
    UniversalAlgebra.relIdeal r Γ))

instance : Algebra O (UniversalAlgebra r Γ) :=
  inferInstanceAs (Algebra O (MvPolynomial (UniversalAlgebra.Generator r Γ) O ⧸
    UniversalAlgebra.relIdeal r Γ))

/-- The quotient map of the presentation. The type `UniversalAlgebra` is this quotient by
definition. -/
private def proj : MvPolynomial (UniversalAlgebra.Generator r Γ) O →ₐ[O] UniversalAlgebra r Γ :=
  Ideal.Quotient.mkₐ O (UniversalAlgebra.relIdeal r Γ)

private theorem proj_surjective : Function.Surjective (proj r Γ) :=
  Ideal.Quotient.mkₐ_surjective O (UniversalAlgebra.relIdeal r Γ)

private theorem proj_eq_proj {p q : MvPolynomial (UniversalAlgebra.Generator r Γ) O}
    (h : UniversalAlgebra.Relation r Γ (p - q)) : proj r Γ p = proj r Γ q :=
  (Ideal.Quotient.mkₐ_eq_mk O (UniversalAlgebra.relIdeal r Γ)).symm ▸
    Ideal.Quotient.eq.mpr (Ideal.subset_span h)

private theorem proj_X_algebraMap {n : ℕ} (γ : Fin n → Γ) (a : O) :
    proj r Γ (X ⟨n, γ, algebraMap O _ a⟩) = algebraMap O _ a :=
  (proj_eq_proj r Γ (.scalar γ a)).trans (algHom_C _ a)

/-- The universal relative pseudocharacter of `Γ`. Its value at an invariant function and a tuple in
`Γ` is the corresponding generator of the universal algebra. -/
def universal : RelativePseudocharacter r Γ (UniversalAlgebra r Γ) where
  toAlgHom n := AlgHom.pi fun γ ↦
    { toFun f := proj r Γ (X ⟨n, γ, f⟩)
      map_one' := by simpa only [map_one] using proj_X_algebraMap r Γ γ 1
      map_mul' f g := (proj_eq_proj r Γ (.mul γ f g)).trans (map_mul _ _ _)
      map_zero' := by simpa only [map_zero] using proj_X_algebraMap r Γ γ 0
      map_add' f g := (proj_eq_proj r Γ (.add γ f g)).trans (map_add _ _ _)
      commutes' := proj_X_algebraMap r Γ γ }
  toAlgHom_reindexInvariants ζ f γ := proj_eq_proj r Γ (.reindex ζ γ f)
  toAlgHom_mergeInvariants f γ := proj_eq_proj r Γ (.merge γ f)

private theorem universal_apply {n : ℕ} (f : r.tupleInvariantsAlong (Fin n)) (γ : Fin n → Γ) :
    (universal r Γ).toAlgHom n f γ = proj r Γ (X ⟨n, γ, f⟩) :=
  rfl

end Presentation

variable {r : C →ₐc[O] N} {Γ Γ' Γ'' : Type*} {n : ℕ}

section Mul

variable [Mul Γ]

/-- Each element of the universal algebra is a value of the universal relative pseudocharacter. -/
theorem exists_universal_eq (b : UniversalAlgebra r Γ) :
    ∃ (n : ℕ) (f : r.tupleInvariantsAlong (Fin n)) (γ : Fin n → Γ),
      (universal r Γ).toAlgHom n f γ = b := by
  obtain ⟨p, rfl⟩ := proj_surjective r Γ b
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, algebraMap O _ a, Fin.elim0, ?_⟩
    rw [← algebraMap_eq, AlgHom.commutes, AlgHom.commutes, Pi.algebraMap_apply]
  | add p q hp hq =>
    obtain ⟨_, f, γ, hf⟩ := hp
    obtain ⟨_, g, δ, hg⟩ := hq
    exact ⟨_, reindexInvariants (Fin.castAdd _) f + reindexInvariants (Fin.natAdd _) g,
      Fin.append γ δ, by
        rw [map_add, map_add, Pi.add_apply, toAlgHom_reindexInvariants_castAdd,
          toAlgHom_reindexInvariants_natAdd, hf, hg]⟩
  | mul_X p i hp =>
    obtain ⟨_, f, γ, hf⟩ := hp
    exact ⟨_, reindexInvariants (Fin.castAdd _) f * reindexInvariants (Fin.natAdd _) i.2.2,
      Fin.append γ i.2.1, by
        rw [map_mul, map_mul, Pi.mul_apply, toAlgHom_reindexInvariants_castAdd,
          toAlgHom_reindexInvariants_natAdd, hf, universal_apply]⟩

/-- The values of the universal relative pseudocharacter generate the universal algebra. -/
theorem adjoin_universal :
    Algebra.adjoin O {b | ∃ (n : ℕ) (f : r.tupleInvariantsAlong (Fin n)) (γ : Fin n → Γ),
      (universal r Γ).toAlgHom n f γ = b} = ⊤ :=
  Algebra.eq_top_iff.mpr fun b ↦ Algebra.subset_adjoin (exists_universal_eq b)

/-! ### The representing bijection -/

section HomEquiv

variable {A B : Type*} [Semiring A] [Algebra O A] [Semiring B] [Algebra O B]

/-- The homomorphism from the polynomial algebra that a relative pseudocharacter gives. -/
private def eval (Θ : RelativePseudocharacter r Γ A) :
    MvPolynomial (UniversalAlgebra.Generator r Γ) O →ₐ[O] A :=
  aevalOfCommute (fun p : UniversalAlgebra.Generator r Γ ↦ Θ.toAlgHom p.1 p.2.2 p.2.1)
    fun _ _ ↦ Θ.commute_toAlgHom _ _ _ _

private theorem eval_X (Θ : RelativePseudocharacter r Γ A) (f : r.tupleInvariantsAlong (Fin n))
    (γ : Fin n → Γ) : eval Θ (X ⟨n, γ, f⟩) = Θ.toAlgHom n f γ :=
  aevalOfCommute_X _ _ _

private theorem relIdeal_le_ker (Θ : RelativePseudocharacter r Γ A) :
    UniversalAlgebra.relIdeal r Γ ≤ RingHom.ker (eval Θ).toRingHom := by
  refine Ideal.span_le.mpr fun p hp ↦ ?_
  cases hp <;> exact (RingHom.sub_mem_ker_iff_eq _).mpr (by simp [eval_X])

/-- The homomorphism from the universal algebra that a relative pseudocharacter gives. -/
private def desc (Θ : RelativePseudocharacter r Γ A) : UniversalAlgebra r Γ →ₐ[O] A :=
  Ideal.Quotient.liftₐ (UniversalAlgebra.relIdeal r Γ) (eval Θ) fun _ hp ↦
    RingHom.mem_ker.mp (relIdeal_le_ker Θ hp)

private theorem desc_comp_proj (Θ : RelativePseudocharacter r Γ A) :
    (desc Θ).comp (proj r Γ) = eval Θ :=
  Ideal.Quotient.liftₐ_comp (UniversalAlgebra.relIdeal r Γ) (eval Θ) fun _ hp ↦
    RingHom.mem_ker.mp (relIdeal_le_ker Θ hp)

private theorem desc_universal (Θ : RelativePseudocharacter r Γ A)
    (f : r.tupleInvariantsAlong (Fin n)) (γ : Fin n → Γ) :
    desc Θ ((universal r Γ).toAlgHom n f γ) = Θ.toAlgHom n f γ := by
  rw [universal_apply, ← AlgHom.comp_apply, desc_comp_proj, eval_X]

/-- Two homomorphisms from the universal algebra are equal if they agree on the values of the
universal relative pseudocharacter. -/
@[ext]
theorem UniversalAlgebra.algHom_ext {φ ψ : UniversalAlgebra r Γ →ₐ[O] A}
    (h : ∀ n (f : r.tupleInvariantsAlong (Fin n)) (γ : Fin n → Γ),
      φ ((universal r Γ).toAlgHom n f γ) = ψ ((universal r Γ).toAlgHom n f γ)) : φ = ψ :=
  AlgHom.ext fun b ↦ by
    obtain ⟨n, f, γ, rfl⟩ := exists_universal_eq b
    exact h n f γ

/-- **The universal algebra represents relative pseudocharacters.** For each `O`-algebra `A`, the
homomorphisms from the universal algebra to `A` are in bijection with the relative pseudocharacters
of `Γ` with values in `A`. A homomorphism `ψ` gives the image of the universal relative
pseudocharacter under `ψ`. The algebra `A` does not have to be commutative, because the values of a
relative pseudocharacter commute. -/
def homEquiv : (UniversalAlgebra r Γ →ₐ[O] A) ≃ RelativePseudocharacter r Γ A where
  toFun ψ := (universal r Γ).map ψ
  invFun := desc
  left_inv ψ := UniversalAlgebra.algHom_ext fun n f γ ↦ by rw [desc_universal, map_apply]
  right_inv Θ := ext_apply fun n f γ ↦ by rw [map_apply, desc_universal]

/-- The relative pseudocharacter of a homomorphism `ψ` is the image of the universal one under
`ψ`. -/
theorem homEquiv_apply (ψ : UniversalAlgebra r Γ →ₐ[O] A) :
    homEquiv ψ = (universal r Γ).map ψ :=
  (rfl)

/-- The values of the relative pseudocharacter of `ψ` are the values of `ψ` at the universal
values. -/
@[simp]
theorem homEquiv_toAlgHom_apply (ψ : UniversalAlgebra r Γ →ₐ[O] A)
    (f : r.tupleInvariantsAlong (Fin n)) (γ : Fin n → Γ) :
    (homEquiv ψ).toAlgHom n f γ = ψ ((universal r Γ).toAlgHom n f γ) := by
  rw [homEquiv_apply, map_apply]

/-- The homomorphism of `Θ` sends the universal values to the values of `Θ`. -/
@[simp]
theorem homEquiv_symm_universal (Θ : RelativePseudocharacter r Γ A)
    (f : r.tupleInvariantsAlong (Fin n)) (γ : Fin n → Γ) :
    homEquiv.symm Θ ((universal r Γ).toAlgHom n f γ) = Θ.toAlgHom n f γ :=
  desc_universal Θ f γ

/-- The image of the universal relative pseudocharacter under the homomorphism of `Θ` is `Θ`. -/
@[simp]
theorem map_homEquiv_symm_universal (Θ : RelativePseudocharacter r Γ A) :
    (universal r Γ).map (homEquiv.symm Θ) = Θ := by
  rw [← homEquiv_apply, Equiv.apply_symm_apply]

/-- The identity of the universal algebra corresponds to the universal relative pseudocharacter. -/
@[simp]
theorem homEquiv_id : homEquiv (AlgHom.id O (UniversalAlgebra r Γ)) = universal r Γ := by
  rw [homEquiv_apply, map_id]

/-- The representing bijection is natural in the coefficient algebra. -/
@[simp]
theorem homEquiv_comp (φ : A →ₐ[O] B) (ψ : UniversalAlgebra r Γ →ₐ[O] A) :
    homEquiv (φ.comp ψ) = (homEquiv ψ).map φ := by
  rw [homEquiv_apply, homEquiv_apply, map_map]

/-- The inverse of the representing bijection is natural in the coefficient algebra. -/
@[simp]
theorem homEquiv_symm_map (φ : A →ₐ[O] B) (Θ : RelativePseudocharacter r Γ A) :
    homEquiv.symm (Θ.map φ) = φ.comp (homEquiv.symm Θ) := by
  rw [Equiv.symm_apply_eq, homEquiv_comp, Equiv.apply_symm_apply]

/-! ### Functoriality -/

section Restrict

variable {N' N'' : Type*} [CommSemiring N'] [Bialgebra O N'] {r' : C →ₐc[O] N'}
  [CommSemiring N''] [Bialgebra O N''] {r'' : C →ₐc[O] N''}

variable (Γ) in
/-- The homomorphism of universal algebras that an inclusion of algebras of invariant functions
induces. It represents the restriction of relative pseudocharacters. -/
def UniversalAlgebra.restrict
    (h : ∀ n, r.tupleInvariantsAlong (Fin n) ≤ r'.tupleInvariantsAlong (Fin n)) :
    UniversalAlgebra r Γ →ₐ[O] UniversalAlgebra r' Γ :=
  homEquiv.symm ((universal r' Γ).restrict h)

@[simp]
theorem UniversalAlgebra.restrict_universal
    (h : ∀ n, r.tupleInvariantsAlong (Fin n) ≤ r'.tupleInvariantsAlong (Fin n))
    (f : r.tupleInvariantsAlong (Fin n)) (γ : Fin n → Γ) :
    restrict Γ h ((universal r Γ).toAlgHom n f γ) =
      (universal r' Γ).toAlgHom n (Subalgebra.inclusion (h n) f) γ := by
  rw [restrict, homEquiv_symm_universal, restrict_apply]

/-- The representing bijection is natural in the algebras of invariant functions. -/
theorem homEquiv_comp_restrict
    (h : ∀ n, r.tupleInvariantsAlong (Fin n) ≤ r'.tupleInvariantsAlong (Fin n))
    (ψ : UniversalAlgebra r' Γ →ₐ[O] A) :
    homEquiv (ψ.comp (UniversalAlgebra.restrict Γ h)) = (homEquiv ψ).restrict h :=
  ext_apply fun n f γ ↦ by simp

/-- The homomorphism that an inclusion of algebras of invariant functions induces corresponds to the
restriction of the universal relative pseudocharacter. -/
@[simp]
theorem homEquiv_universalAlgebraRestrict
    (h : ∀ n, r.tupleInvariantsAlong (Fin n) ≤ r'.tupleInvariantsAlong (Fin n)) :
    homEquiv (UniversalAlgebra.restrict Γ h) = (universal r' Γ).restrict h :=
  homEquiv.apply_symm_apply _

/-- The inverse of the representing bijection is natural in the algebras of invariant functions. -/
@[simp]
theorem homEquiv_symm_restrict
    (h : ∀ n, r.tupleInvariantsAlong (Fin n) ≤ r'.tupleInvariantsAlong (Fin n))
    (Θ : RelativePseudocharacter r' Γ A) :
    homEquiv.symm (Θ.restrict h) =
      (homEquiv.symm Θ).comp (UniversalAlgebra.restrict Γ h) := by
  rw [Equiv.symm_apply_eq, homEquiv_comp_restrict, Equiv.apply_symm_apply]

@[simp]
theorem UniversalAlgebra.restrict_self
    (h : ∀ n, r.tupleInvariantsAlong (Fin n) ≤ r.tupleInvariantsAlong (Fin n)) :
    restrict Γ h = AlgHom.id O (UniversalAlgebra r Γ) :=
  homEquiv.injective <| by simp [restrict]

theorem UniversalAlgebra.restrict_comp_restrict
    (h : ∀ n, r.tupleInvariantsAlong (Fin n) ≤ r'.tupleInvariantsAlong (Fin n))
    (h' : ∀ n, r'.tupleInvariantsAlong (Fin n) ≤ r''.tupleInvariantsAlong (Fin n)) :
    (restrict Γ h').comp (restrict Γ h) = restrict Γ fun n ↦ (h n).trans (h' n) :=
  algHom_ext fun n f γ ↦ by simp [Subalgebra.inclusion_inclusion]

/-- Two successive restriction homomorphisms agree with the one of the composite inclusion. -/
@[simp]
theorem UniversalAlgebra.restrict_restrict
    (h : ∀ n, r.tupleInvariantsAlong (Fin n) ≤ r'.tupleInvariantsAlong (Fin n))
    (h' : ∀ n, r'.tupleInvariantsAlong (Fin n) ≤ r''.tupleInvariantsAlong (Fin n))
    (b : UniversalAlgebra r Γ) :
    restrict Γ h' (restrict Γ h b) = restrict Γ (fun n ↦ (h n).trans (h' n)) b :=
  AlgHom.congr_fun (restrict_comp_restrict h h') b

variable (Γ) in
/-- The universal algebras for two groups `N` and `N'` with the same algebras of invariant functions
are isomorphic. For example, `N = H⁰` and `N' = H` for connected `H`. -/
def UniversalAlgebra.congr
    (h : ∀ n, r.tupleInvariantsAlong (Fin n) = r'.tupleInvariantsAlong (Fin n)) :
    UniversalAlgebra r Γ ≃ₐ[O] UniversalAlgebra r' Γ :=
  .ofAlgHom (restrict Γ fun n ↦ (h n).le) (restrict Γ fun n ↦ (h n).ge)
    ((restrict_comp_restrict _ _).trans (restrict_self _))
    ((restrict_comp_restrict _ _).trans (restrict_self _))

@[simp]
theorem UniversalAlgebra.congr_apply
    (h : ∀ n, r.tupleInvariantsAlong (Fin n) = r'.tupleInvariantsAlong (Fin n))
    (b : UniversalAlgebra r Γ) : congr Γ h b = restrict Γ (fun n ↦ (h n).le) b :=
  (rfl)

@[simp]
theorem UniversalAlgebra.congr_symm
    (h : ∀ n, r.tupleInvariantsAlong (Fin n) = r'.tupleInvariantsAlong (Fin n)) :
    (congr Γ h).symm = congr Γ fun n ↦ (h n).symm :=
  (rfl)

end Restrict

end HomEquiv

end Mul

section Map

variable [MulOne Γ] [MulOne Γ'] [MulOne Γ''] {A : Type*} [Semiring A] [Algebra O A]

variable (r) in
/-- The homomorphism of universal algebras that `g : Γ → Γ'` induces. It represents the restriction
of relative pseudocharacters along `g`. -/
def UniversalAlgebra.map (g : Γ →* Γ') : UniversalAlgebra r Γ →ₐ[O] UniversalAlgebra r Γ' :=
  homEquiv.symm ((universal r Γ').comap g)

/-- The homomorphism that `g` induces sends the universal value at `γ` to the one at `g ∘ γ`. -/
@[simp]
theorem UniversalAlgebra.map_universal (g : Γ →* Γ') (f : r.tupleInvariantsAlong (Fin n))
    (γ : Fin n → Γ) :
    map r g ((universal r Γ).toAlgHom n f γ) = (universal r Γ').toAlgHom n f (g ∘ γ) := by
  rw [map, homEquiv_symm_universal, comap_apply]

/-- The representing bijection is natural in `Γ`. -/
theorem homEquiv_comp_universalAlgebraMap (g : Γ →* Γ') (ψ : UniversalAlgebra r Γ' →ₐ[O] A) :
    homEquiv (ψ.comp (UniversalAlgebra.map r g)) = (homEquiv ψ).comap g :=
  ext_apply fun n f γ ↦ by simp

/-- The homomorphism that `g` induces corresponds to the restriction of the universal relative
pseudocharacter along `g`. -/
@[simp]
theorem homEquiv_universalAlgebraMap (g : Γ →* Γ') :
    homEquiv (UniversalAlgebra.map r g) = (universal r Γ').comap g :=
  homEquiv.apply_symm_apply _

/-- The inverse of the representing bijection is natural in `Γ`. -/
@[simp]
theorem homEquiv_symm_comap (g : Γ →* Γ') (Θ : RelativePseudocharacter r Γ' A) :
    homEquiv.symm (Θ.comap g) = (homEquiv.symm Θ).comp (UniversalAlgebra.map r g) := by
  rw [Equiv.symm_apply_eq, homEquiv_comp_universalAlgebraMap, Equiv.apply_symm_apply]

@[simp]
theorem UniversalAlgebra.map_id :
    map r (MonoidHom.id Γ) = AlgHom.id O (UniversalAlgebra r Γ) :=
  algHom_ext fun n f γ ↦ by simp

theorem UniversalAlgebra.map_comp (g' : Γ' →* Γ'') (g : Γ →* Γ') :
    map r (g'.comp g) = (map r g').comp (map r g) :=
  algHom_ext fun n f γ ↦ by simp [Function.comp_assoc]

/-- Two successive induced homomorphisms agree with the one that the composite induces. -/
@[simp]
theorem UniversalAlgebra.map_map (g' : Γ' →* Γ'') (g : Γ →* Γ') (b : UniversalAlgebra r Γ) :
    map r g' (map r g b) = map r (g'.comp g) b :=
  (AlgHom.congr_fun (map_comp g' g) b).symm

section Restrict

variable {N' : Type*} [CommSemiring N'] [Bialgebra O N'] {r' : C →ₐc[O] N'}

/-- The functorialities in `Γ` and in the algebras of invariant functions commute. -/
theorem UniversalAlgebra.map_comp_restrict (g : Γ →* Γ')
    (h : ∀ n, r.tupleInvariantsAlong (Fin n) ≤ r'.tupleInvariantsAlong (Fin n)) :
    (map r' g).comp (restrict Γ h) = (restrict Γ' h).comp (map r g) :=
  algHom_ext fun n f γ ↦ by simp

/-- The functorialities in `Γ` and in the algebras of invariant functions commute, at an element. -/
@[simp]
theorem UniversalAlgebra.map_restrict (g : Γ →* Γ')
    (h : ∀ n, r.tupleInvariantsAlong (Fin n) ≤ r'.tupleInvariantsAlong (Fin n))
    (b : UniversalAlgebra r Γ) : map r' g (restrict Γ h b) = restrict Γ' h (map r g b) :=
  AlgHom.congr_fun (map_comp_restrict g h) b

end Restrict

/-- A surjective homomorphism `Γ → Γ'` induces a surjective homomorphism of universal algebras. -/
theorem UniversalAlgebra.map_surjective {g : Γ →* Γ'} (hg : Function.Surjective g) :
    Function.Surjective (map r g) := fun b ↦ by
  obtain ⟨n, f, γ, rfl⟩ := exists_universal_eq b
  obtain ⟨δ, rfl⟩ := hg.comp_left γ
  exact ⟨_, map_universal g f δ⟩

end Map

end TauCeti.HopfAlgebra.RelativePseudocharacter
