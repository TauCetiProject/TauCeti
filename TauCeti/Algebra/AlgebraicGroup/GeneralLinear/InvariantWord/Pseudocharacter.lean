/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.InvariantWord.Trace
public import TauCeti.Algebra.AlgebraicGroup.InvariantWord.Pseudocharacter
public import TauCeti.RingTheory.PolynomialLaw.Determinant.OfPseudocharacter
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.Algebra.MonoidAlgebra.CyclicLinearForm
import TauCeti.RepresentationTheory.Character.TraceIdentities
import TauCeti.RingTheory.PolynomialLaw.Determinant.Pseudocharacter
import TauCeti.RingTheory.PolynomialLaw.Determinant.Reconstruction
import TauCeti.RingTheory.Pseudocharacter.MonoidAlgebra

/-!
# Excursion characters of the general linear group are pseudocharacters

Let `k` be a commutative ring, let a group `Q` act trivially on `GL_d` over `k`, and let
`q : Γ →* Q` be a homomorphism. A homomorphism `χ` from the invariant word algebra of `Γ` and `GL_d`
to a commutative `k`-algebra `B` is a system of values of the invariant functions on tuples in
`GL_d` at the tuples in `Γ`. Its values at the matrix trace define a linear map `B[Γ] → B`, the
trace function of `χ`. If `χ` is the evaluation at a homomorphism `ρ : Γ →* GL_d(B)`, this is the
trace of the representation of `B[Γ]` that `ρ` defines.

The trace function is always a `d`-dimensional pseudocharacter, because the traces of words satisfy
the pseudocharacter identity as functions on tuples of matrices. Let `k` be a `ℚ`-algebra. As the
traces of words generate the invariant functions, `χ` is determined by its trace function. If
`L` is an algebraically closed field over `k`, then the Taylor–Rouquier theorem shows that each
pseudocharacter on `L[Γ]` occurs. So the following sets are in bijection:

* the homomorphisms from the invariant word algebra to `L`;
* the `d`-dimensional pseudocharacters on `L[Γ]`;
* the `d`-dimensional determinants on `L[Γ]`;
* the semisimple homomorphisms `Γ →* GL_d(L)` up to conjugation.

The bijections between the first three sets remain valid for an integral domain `B` over `k` instead
of `L`: over an algebraic closure of the field of fractions, the values of an excursion character
are polynomials in the values of its trace function, so they are in `B` if those are.

All results include `d = 0`. The assumption on `k` is essential: in characteristic `2` the zero map
is the trace of the trivial representations of dimensions `0` and `2`.

## Main definitions

* `TauCeti.GeneralLinear.excursionTrace`: the trace function.
* `TauCeti.GeneralLinear.excursionTraceEquiv`, `TauCeti.GeneralLinear.excursionDeterminantEquiv`:
  the bijections with pseudocharacters and with determinants.
* `TauCeti.GeneralLinear.pseudocharacterTraceEquiv`: the bijection between the two notions of
  pseudocharacter for `GL_d`.

## Main results

* `TauCeti.GeneralLinear.cycleSum_wordTrace`: the traces of words satisfy the pseudocharacter
  identity.
* `TauCeti.GeneralLinear.isPseudocharacter_excursionTrace`: the trace function is a pseudocharacter.
* `TauCeti.GeneralLinear.excursionTrace_injective`: it determines the excursion character.
* `TauCeti.GeneralLinear.exists_excursionTrace_eq`: each pseudocharacter with values in an integral
  domain over a `ℚ`-algebra is a trace function.
* `TauCeti.GeneralLinear.excursionTrace_evalInvariantWord`,
  `TauCeti.GeneralLinear.toLaw_excursionDeterminantEquiv_evalInvariantWord`: the trace function and
  the determinant of the evaluation at `ρ` are the trace and the determinant of `ρ`.
* `TauCeti.GeneralLinear.exists_evalInvariantWord_eq_and_forall_exists_conj`: each excursion
  character is the evaluation at a semisimple homomorphism, unique up to conjugation.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), Remark 11.8.
* C. Procesi, *The invariant theory of `n × n` matrices*, Adv. Math. 19 (1976), 306-381.
* R. Taylor, *Galois representations associated to Siegel modular forms of low weight*,
  Duke Math. J. 63 (1991), 281–332, Theorem 1.
* [G. Chenevier, *The p-adic analytic space of pseudocharacters of a profinite group and
  pseudorepresentations over arbitrary rings*](https://arxiv.org/abs/0809.0415)
-/

public section

open CategoryTheory TauCeti.HopfAlgebra TauCeti.InvariantWordAlgebra MonoidAlgebra
open scoped MatrixGroups

universe u v w a

namespace TauCeti.GeneralLinear

noncomputable section

variable {k : Type u} [CommRing k] {Q : Type v} [Group Q] {Γ : Type w} [Group Γ] {q : Γ →* Q}
  {d : ℕ}

section CommRing

variable {B : Type*} [CommRing B] [Algebra k B]

/-- The trace function of a homomorphism `χ` from the invariant word algebra of `Γ` and `GL_d` to
`B`, extended linearly to the group algebra: it sends `γ` to the value of `χ` at the class of the
trace at `γ`. -/
def excursionTrace
    (χ : InvariantWordAlgebra (pointsFunctor (H := coordinateHopfAlgebra k d) :
      CommAlgCat.{a} k ⥤ _) (fun _ ↦ (1 : Q →* MulAut _)) (map_one_apply _) q →ₐ[k] B) :
    B[Γ] →ₗ[B] B :=
  (basis Γ B).constr B fun γ ↦ χ (ι _ _ (map_one_apply _) q (fun _ ↦ γ) traceInvariant)

variable {χ : InvariantWordAlgebra (pointsFunctor (H := coordinateHopfAlgebra k d) :
      CommAlgCat.{a} k ⥤ _) (fun _ ↦ (1 : Q →* MulAut _)) (map_one_apply _) q →ₐ[k] B}

@[simp]
theorem excursionTrace_single (γ : Γ) (b : B) :
    excursionTrace χ (single γ b) =
      b * χ (ι _ _ (map_one_apply _) q (fun _ ↦ γ) traceInvariant) := by
  rw [excursionTrace, basis_constr_single, smul_eq_mul]

/-- The traces of the words in a tuple satisfy the pseudocharacter identity. -/
theorem cycleSum_wordTrace (n : ℕ) (w : Fin (d + 1) → FreeGroup (Fin n)) :
    cycleSum (wordTrace.{u, v, a} (k := k) (Q := Q) (d := d)) w = 0 := by
  refine Subtype.ext <| funext fun R ↦ funext fun x ↦ ?_
  let ev := ((Pi.evalRingHom _ x).comp (Pi.evalRingHom _ R)).comp
    (invariants (pointsFunctor (H := coordinateHopfAlgebra k d))
        (fun _ ↦ (1 : Q →* MulAut _))
        (map_one_apply (pointsFunctor (R := k) (H := coordinateHopfAlgebra k d))) n).val.toRingHom
  let M : FreeGroup (Fin n) →* Matrix (Fin d) (Fin d) R :=
    (Units.coeHom _).comp (FreeGroup.lift fun i ↦ pointsMulEquiv d (x i).left)
  have h : ev ∘ wordTrace (k := k) (Q := Q) (d := d) = Matrix.traceLinearMap (Fin d) R R ∘ M :=
    funext fun w ↦ wordTrace_apply w R x
  have hM := Matrix.isPseudocharacter_traceLinearMap (Fin d) R
  rw [Fintype.card_fin] at hM
  have hev : ev (cycleSum wordTrace w) = ev 0 := by
    rw [map_cycleSum, h, ← cycleSum_comp, hM.cycleSum_eq_zero, map_zero]
  exact hev

variable (χ) in
/-- **The trace function of an excursion character is a pseudocharacter** of dimension `d`, over any
commutative ring. -/
theorem isPseudocharacter_excursionTrace : IsPseudocharacter (excursionTrace χ) d := by
  let W := InvariantWordAlgebra (pointsFunctor (H := coordinateHopfAlgebra k d) :
    CommAlgCat.{a} k ⥤ _) (fun _ ↦ (1 : Q →* MulAut _)) (map_one_apply _) q
  let τ (γ : Γ) : W := ι _ _ (map_one_apply _) q (fun _ ↦ γ) traceInvariant
  -- The identities hold in the invariant word algebra, because they hold for traces of words.
  have hτ {n : ℕ} (γ : Fin n → Γ) : τ ∘ FreeGroup.lift γ =
      ι _ _ (map_one_apply _) q γ ∘ wordTrace (k := k) (Q := Q) (d := d) :=
    funext fun w ↦ (ι_wordTrace q γ w).symm
  have h : IsPseudocharacter ((basis Γ W).constr W τ) d := by
    rw [LinearMap.isPseudocharacter_monoidAlgebra_iff]
    simp only [basis_constr_single, one_smul]
    refine ⟨fun x y ↦ ?_, ?_, fun γ ↦ ?_⟩
    · have h₁ := congrFun (hτ ![x, y]) (.of 0 * .of 1)
      have h₂ := congrFun (hτ ![x, y]) (.of 1 * .of 0)
      rw [Function.comp_apply, Function.comp_apply] at h₁ h₂
      rw [wordTrace_mul_comm, ← h₂] at h₁
      simpa using h₁
    · simpa [wordTrace_one] using congrFun (hτ (Fin.elim0 : Fin 0 → Γ)) 1
    · have hγ : γ = FreeGroup.lift γ ∘ FreeGroup.of := funext fun i ↦ by simp
      rw [hγ, cycleSum_comp, hτ, ← map_cycleSum, cycleSum_wordTrace, map_zero]
  exact h.monoidAlgebraBasis_constr_comp χ.toRingHom

/-- Over a `ℚ`-algebra `k`, an excursion character is determined by its trace function. -/
theorem excursionTrace_injective [Small.{a} k] [Algebra ℚ k] :
    Function.Injective (excursionTrace (k := k) (Q := Q) (q := q) (d := d) (B := B) (Γ := Γ) :
      (InvariantWordAlgebra (pointsFunctor (H := coordinateHopfAlgebra k d) :
        CommAlgCat.{a} k ⥤ _) (fun _ ↦ (1 : Q →* MulAut _)) (map_one_apply _) q →ₐ[k] B) → _) :=
  fun χ χ' h ↦ invariantWordAlgebra_algHom_ext fun γ ↦ by
    simpa using LinearMap.congr_fun h (single γ 1)

end CommRing

section Representation

variable {B : Type a} [CommRing B] [Algebra k B]

variable (k q) in
/-- The trace function of the excursion character of a homomorphism `ρ` is the trace of the
representation of the group algebra that `ρ` defines. -/
theorem excursionTrace_evalInvariantWord (ρ : Γ →* GL (Fin d) B) :
    excursionTrace (evalInvariantWord k q ρ) = Matrix.traceLinearMap (Fin d) B B ∘ₗ
      (lift B (Matrix (Fin d) (Fin d) B) Γ ((Units.coeHom _).comp ρ)).toLinearMap := by
  rw [← basis_constr_trace]
  refine (basis Γ B).ext fun γ ↦ ?_
  simp [evalInvariantWord_ι_traceInvariant, -evalInvariantWord_ι]

variable (k q) in
/-- The determinant of the trace function of the excursion character of a homomorphism `ρ` is the
determinant of the representation of the group algebra that `ρ` defines. This is an equality of
polynomial laws. -/
theorem toLaw_toDeterminant_excursionTrace_evalInvariantWord (ρ : Γ →* GL (Fin d) B)
    (hd : IsUnit (d.factorial : B)) :
    ((isPseudocharacter_excursionTrace (evalInvariantWord k q ρ)).toDeterminant hd).toLaw =
      (Determinant.algHomDet
        (lift B (Matrix (Fin d) (Fin d) B) Γ ((Units.coeHom _).comp ρ))).toLaw := by
  -- Two determinants with the same trace are equal; the two degrees are `d` and `card (Fin d)`.
  have h {e : ℕ} (he : e = d) (D : Determinant B B[Γ] d) (E : Determinant B B[Γ] e)
      (htr : D.trace = E.trace) : D.toLaw = E.toLaw := by
    subst he
    rw [Determinant.injective_trace hd.isRegular htr]
  refine h (Fintype.card_fin d) _ _ ?_
  rw [IsPseudocharacter.trace_toDeterminant, excursionTrace_evalInvariantWord]
  ext γ
  simp

end Representation

/-- A nontrivial algebra over a `ℚ`-algebra has characteristic zero. -/
private theorem charZero_of_algebra (k L : Type*) [CommRing k] [Algebra ℚ k] [Ring L] [Nontrivial L]
    [Algebra k L] : CharZero L :=
  let : Algebra ℚ L := Algebra.compHom L (algebraMap ℚ k)
  algebraRat.charZero L

section IsAlgClosed

variable {L : Type a} [Field L] [IsAlgClosed L] [Algebra k L]

variable (k q) in
/-- Over an algebraically closed field `L` of characteristic zero, each `d`-dimensional
pseudocharacter on `L[Γ]` is the trace function of the excursion character of a semisimple
homomorphism from `Γ` to `GL_d(L)`. -/
theorem exists_excursionTrace_evalInvariantWord_eq [CharZero L] {T : L[Γ] →ₗ[L] L}
    (hT : IsPseudocharacter T d) :
    ∃ ρ : Γ →* GL (Fin d) L, (Representation.ofGL ρ).IsSemisimpleRepresentation ∧
      excursionTrace (evalInvariantWord k q ρ) = T := by
  obtain ⟨ρ, hρ, h⟩ := IsPseudocharacter.exists_gl_trace_eq (n := Fin d) (by simpa using hT)
  refine ⟨ρ, hρ, (basis Γ L).ext fun γ ↦ ?_⟩
  simp [evalInvariantWord_ι_traceInvariant, -evalInvariantWord_ι, h]

/-- **The semisimple class of an excursion character.** Let `k` be a commutative `ℚ`-algebra and `L`
an algebraically closed field over `k`. Each homomorphism `χ` from the invariant word algebra of `Γ`
and `GL_d` to `L`, for the trivial action of `Q`, is the evaluation at a semisimple homomorphism
from `Γ` to `GL_d(L)`, which is unique up to conjugation. -/
theorem exists_evalInvariantWord_eq_and_forall_exists_conj [Small.{a} k] [Algebra ℚ k]
    (χ : InvariantWordAlgebra (pointsFunctor (H := coordinateHopfAlgebra k d) :
      CommAlgCat.{a} k ⥤ _) (fun _ ↦ (1 : Q →* MulAut _)) (map_one_apply _) q →ₐ[k] L) :
    ∃ ρ : Γ →* GL (Fin d) L, (Representation.ofGL ρ).IsSemisimpleRepresentation ∧
      evalInvariantWord k q ρ = χ ∧
      ∀ σ : Γ →* GL (Fin d) L, (Representation.ofGL σ).IsSemisimpleRepresentation →
        evalInvariantWord k q σ = χ → ∃ p : GL (Fin d) L, ∀ γ, σ γ = p * ρ γ * p⁻¹ := by
  have := charZero_of_algebra k L
  obtain ⟨ρ, hρ, h⟩ :=
    exists_excursionTrace_evalInvariantWord_eq k q (isPseudocharacter_excursionTrace χ)
  have hχ := excursionTrace_injective h
  exact ⟨ρ, hρ, hχ, fun σ hσ h' ↦
    (evalInvariantWord_eq_iff_exists_conj_eq hρ hσ).mp (hχ.trans h'.symm)⟩

end IsAlgClosed

section IsDomain

variable {B : Type a} [CommRing B] [IsDomain B] [Algebra k B] [Small.{a} k] [Algebra ℚ k]

variable (k q) in
/-- Let `k` be a commutative `ℚ`-algebra and `B` an integral domain over `k`. Each `d`-dimensional
pseudocharacter on `B[Γ]` is the trace function of an excursion character with values in `B`. -/
theorem exists_excursionTrace_eq {T : B[Γ] →ₗ[B] B} (hT : IsPseudocharacter T d) :
    ∃ χ : InvariantWordAlgebra (pointsFunctor (H := coordinateHopfAlgebra k d) :
      CommAlgCat.{a} k ⥤ _) (fun _ ↦ (1 : Q →* MulAut _)) (map_one_apply _) q →ₐ[k] B,
      excursionTrace χ = T := by
  -- Over an algebraic closure `K` of the field of fractions, `T` comes from a homomorphism `ρ`.
  let K := AlgebraicClosure (FractionRing B)
  have := charZero_of_algebra k K
  let f : B →ₐ[k] K := IsScalarTower.toAlgHom k B K
  have hf : Function.Injective f := by
    have : FaithfulSMul B K := .trans B (FractionRing B) K
    exact FaithfulSMul.algebraMap_injective B K
  obtain ⟨τ, rfl⟩ := ((basis Γ B).constr B).surjective T
  obtain ⟨ρ, -, hρ⟩ := exists_excursionTrace_evalInvariantWord_eq k q
    (hT.monoidAlgebraBasis_constr_comp f.toRingHom)
  have hρ' (γ : Γ) : evalInvariantWord k q ρ
      (ι _ _ (map_one_apply _) q (fun _ ↦ γ) traceInvariant) = f (τ γ) := by
    simpa [-evalInvariantWord_ι] using LinearMap.congr_fun hρ (single γ 1)
  -- The values of `ρ` at the generators are in `B`, so all values are.
  have hrange (x) : evalInvariantWord k q ρ x ∈ f.range := by
    have h : (⊤ : Subalgebra k _) ≤ f.range.comap (evalInvariantWord k q ρ) := by
      rw [← adjoin_range_ι_traceInvariant q, Algebra.adjoin_le_iff]
      rintro _ ⟨γ, rfl⟩
      exact ⟨τ γ, (hρ' γ).symm⟩
    exact h Algebra.mem_top
  let χ := (AlgEquiv.ofInjective f hf).symm.toAlgHom.comp
    ((evalInvariantWord k q ρ).codRestrict f.range hrange)
  have hχ (x) : f (χ x) = evalInvariantWord k q ρ x :=
    congrArg Subtype.val ((AlgEquiv.ofInjective f hf).apply_symm_apply ⟨_, hrange x⟩)
  refine ⟨χ, (basis Γ B).ext fun γ ↦ hf ?_⟩
  simp [hχ, hρ', -evalInvariantWord_ι]

/-- **Excursion characters are pseudocharacters.** Let `k` be a commutative `ℚ`-algebra and `B` an
integral domain over `k`, for example an algebraically closed field. The trace function is a
bijection from the homomorphisms from the invariant word algebra of `Γ` and `GL_d` to `B`, for the
trivial action of `Q`, to the `d`-dimensional pseudocharacters on `B[Γ]`. -/
def excursionTraceEquiv :
    (InvariantWordAlgebra (pointsFunctor (H := coordinateHopfAlgebra k d) :
      CommAlgCat.{a} k ⥤ _) (fun _ ↦ (1 : Q →* MulAut _)) (map_one_apply _) q →ₐ[k] B) ≃
    {T : B[Γ] →ₗ[B] B // IsPseudocharacter T d} :=
  .ofBijective (fun χ ↦ ⟨excursionTrace χ, isPseudocharacter_excursionTrace χ⟩)
    ⟨fun _ _ h ↦ excursionTrace_injective (congrArg Subtype.val h), fun T ↦
      (exists_excursionTrace_eq k q T.property).imp fun _ ↦ Subtype.ext⟩

variable (χ : InvariantWordAlgebra (pointsFunctor (H := coordinateHopfAlgebra k d) :
      CommAlgCat.{a} k ⥤ _) (fun _ ↦ (1 : Q →* MulAut _)) (map_one_apply _) q →ₐ[k] B)

@[simp]
theorem coe_excursionTraceEquiv_apply :
    (excursionTraceEquiv χ : B[Γ] →ₗ[B] B) = excursionTrace χ :=
  (rfl)

/-- **Excursion characters are determinants.** Let `k` be a commutative `ℚ`-algebra and `B` an
integral domain over `k`, for example an algebraically closed field. The homomorphisms from the
invariant word algebra of `Γ` and `GL_d` to `B`, for the trivial action of `Q`, are in bijection
with the `d`-dimensional determinants on `B[Γ]`. The bijection preserves the trace. -/
def excursionDeterminantEquiv :
    (InvariantWordAlgebra (pointsFunctor (H := coordinateHopfAlgebra k d) :
      CommAlgCat.{a} k ⥤ _) (fun _ ↦ (1 : Q →* MulAut _)) (map_one_apply _) q →ₐ[k] B) ≃
    Determinant B B[Γ] d :=
  excursionTraceEquiv.trans (Determinant.traceEquiv (by
    have h : IsUnit (d.factorial : ℚ) := (Nat.cast_ne_zero.mpr d.factorial_ne_zero).isUnit
    simpa using h.map ((algebraMap k B).comp (algebraMap ℚ k)))).symm

/-- The trace of the determinant of an excursion character is its trace function. -/
@[simp]
theorem trace_excursionDeterminantEquiv :
    (excursionDeterminantEquiv χ).trace = excursionTrace χ := by
  simp [excursionDeterminantEquiv]

variable (k q) in
/-- The determinant of the excursion character of a homomorphism `ρ` is the determinant of the
representation of the group algebra that `ρ` defines, as a polynomial law. -/
theorem toLaw_excursionDeterminantEquiv_evalInvariantWord (ρ : Γ →* GL (Fin d) B) :
    (excursionDeterminantEquiv (evalInvariantWord k q ρ)).toLaw = (Determinant.algHomDet
      (lift B (Matrix (Fin d) (Fin d) B) Γ ((Units.coeHom _).comp ρ))).toLaw := by
  simpa [excursionDeterminantEquiv] using
    toLaw_toDeterminant_excursionTrace_evalInvariantWord k q ρ _

end IsDomain

section Pseudocharacter

variable {B : Type u} [CommRing B] [IsDomain B] [Algebra k B] [Algebra ℚ k]

/-- **The two notions of pseudocharacter for `GL_d` agree.** Let `k` be a commutative `ℚ`-algebra
and `B` an integral domain over `k`, for example an algebraically closed field. The pseudocharacters
of `Γ` for the group scheme `GL_d`, which are given by invariant functions on tuples, are in
bijection with the `d`-dimensional pseudocharacters on `B[Γ]`, which are given by a trace
function. -/
def pseudocharacterTraceEquiv :
    HopfAlgebra.Pseudocharacter k (coordinateHopfAlgebra k d) Γ B ≃
      {T : B[Γ] →ₗ[B] B // IsPseudocharacter T d} :=
  Pseudocharacter.wordAlgebraHomEquiv.symm.trans excursionTraceEquiv

/-- The trace function of a pseudocharacter for `GL_d` is its value at the matrix trace. -/
@[simp]
theorem pseudocharacterTraceEquiv_apply_single
    (Θ : HopfAlgebra.Pseudocharacter k (coordinateHopfAlgebra k d) Γ B) (γ : Γ) (b : B) :
    (pseudocharacterTraceEquiv Θ : B[Γ] →ₗ[B] B) (single γ b) =
      b * Θ.toAlgHom 1 (ofPointInvariants (1 : Fin 1 → Unit) traceInvariant) fun _ ↦ γ := by
  simp [pseudocharacterTraceEquiv]

end Pseudocharacter

end

end TauCeti.GeneralLinear
