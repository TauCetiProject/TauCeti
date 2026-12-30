/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.InvariantWord.Trace
public import TauCeti.Algebra.AlgebraicGroup.InvariantWord.Pseudocharacter
public import TauCeti.RingTheory.PolynomialLaw.Determinant.OfPseudocharacter
import Mathlib.Data.Nat.Factorial.NatCast
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import TauCeti.Algebra.Algebra.Hom
import TauCeti.RepresentationTheory.Character.TraceIdentities
import TauCeti.RingTheory.PolynomialLaw.Determinant.Reconstruction
import TauCeti.RingTheory.Pseudocharacter.MonoidAlgebra

/-!
# Excursion characters of the general linear group are pseudocharacters

Let `k` be a commutative ring, let a group `Q` act trivially on `GL_d` over `k`, and let
`q : Γ →* Q` be a homomorphism. A homomorphism `χ` from the invariant word algebra of `Γ` and `GL_d`
to a commutative `k`-algebra `B` is called an *excursion character* with values in `B`. It is a
system of values of the invariant functions on tuples in `GL_d` at the tuples in `Γ`. Its values at
the matrix trace define a linear map `B[Γ] → B`, the trace function of `χ`. If `χ` is the evaluation
at a homomorphism `ρ : Γ →* GL_d(B)`, this is the trace of the representation of `B[Γ]` that `ρ`
defines.

The trace function is always a `d`-dimensional pseudocharacter, because the traces of words satisfy
the pseudocharacter identity as functions on tuples of matrices. Let `B` be a `ℚ`-algebra. The
traces of words generate the invariant functions up to integer factors, so `χ` is determined by its
trace function. If `L` is an algebraically closed field of characteristic zero over `k`, then the
Taylor–Rouquier theorem shows that each pseudocharacter on `L[Γ]` occurs. So the following sets are
in bijection, for example for `k = ℤ_ℓ`:

* the homomorphisms from the invariant word algebra to `L`;
* the `d`-dimensional pseudocharacters on `L[Γ]`;
* the `d`-dimensional determinants on `L[Γ]`;
* the semisimple homomorphisms `Γ →* GL_d(L)` up to conjugation.

The bijections between the first three sets remain valid for a reduced commutative `ℚ`-algebra `B`
over `k` instead of `L`. Such a ring embeds into a product of algebraically closed fields. There the
values of an excursion character are polynomials in the values of its trace function up to integer
factors, so they are in `B` if those are.

All results include `d = 0`. The assumption on the characteristic is essential. Take an element
`λ ≠ 0, 1` of the field with four elements. The homomorphisms from `ℤ` to `GL_2` that send `1` to
the identity matrix and to `λ` times the identity matrix have the same trace function, which is
zero, but their determinants are different.

## Main definitions

* `TauCeti.GeneralLinear.excursionTraceEquiv`, `TauCeti.GeneralLinear.excursionDeterminantEquiv`:
  the bijections with pseudocharacters and with determinants.
* `TauCeti.GeneralLinear.pseudocharacterTraceEquiv`: the bijection between the two notions of
  pseudocharacter for `GL_d`.

## Main results

* `TauCeti.GeneralLinear.cycleSum_wordTrace_eq_zero`: the traces of words satisfy the
  pseudocharacter identity.
* `AlgHom.isPseudocharacter_excursionTrace`: the trace function is a pseudocharacter.
* `TauCeti.GeneralLinear.exists_excursionTrace_eq`: each pseudocharacter with values in a reduced
  `ℚ`-algebra is a trace function.
* `TauCeti.GeneralLinear.toLaw_excursionDeterminantEquiv_evalInvariantWord`: the determinant of the
  evaluation at `ρ` is the determinant of `ρ`.
* `AlgHom.exists_evalInvariantWord_eq_and_forall_exists_conj`: each excursion character is the
  evaluation at a semisimple homomorphism, unique up to conjugation.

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

/-- The traces of the words in a tuple satisfy the pseudocharacter identity. -/
theorem cycleSum_wordTrace_eq_zero (n : ℕ) (w : Fin (d + 1) → FreeGroup (Fin n)) :
    cycleSum (wordTrace.{u, v, a} (k := k) (Q := Q) (d := d)) w = 0 := by
  refine Subtype.ext <| funext fun R ↦ funext fun x ↦ ?_
  -- The evaluation at the tuple `x`.
  let ev := ((Pi.evalRingHom _ x).comp (Pi.evalRingHom _ R)).comp
    (invariants (pointsFunctor (H := coordinateHopfAlgebra k d))
        (fun _ ↦ (1 : Q →* MulAut _))
        (map_one_apply (pointsFunctor (R := k) (H := coordinateHopfAlgebra k d))) n).val.toRingHom
  let M : FreeGroup (Fin n) →* Matrix (Fin d) (Fin d) R :=
    (Units.coeHom _).comp (FreeGroup.lift fun i ↦ pointsMulEquiv d (x i).left)
  have h : ev ∘ wordTrace (k := k) (Q := Q) (d := d) = Matrix.traceLinearMap (Fin d) R R ∘ M :=
    funext fun w ↦ wordTrace_apply w R x
  have hM := isPseudocharacter_traceLinearMap (Fin d) R
  rw [Fintype.card_fin] at hM
  have hev : ev (cycleSum wordTrace w) = ev 0 := by
    rw [map_cycleSum, h, ← cycleSum_comp, hM.cycleSum_eq_zero, map_zero]
  -- `exact`, because `ev f` is the value of `f` at `x` only after unfolding `ev`.
  exact hev

/-- **The trace function of an excursion character is a pseudocharacter** of dimension `d`, over any
commutative ring. -/
theorem _root_.AlgHom.isPseudocharacter_excursionTrace
    (χ : InvariantWordAlgebra (pointsFunctor (H := coordinateHopfAlgebra k d) :
      CommAlgCat.{a} k ⥤ _) (fun _ ↦ (1 : Q →* MulAut _)) (map_one_apply _) q →ₐ[k] B) :
    IsPseudocharacter χ.excursionTrace d := by
  -- The cycle sums are values of `χ` at cycle sums of traces of words, which are zero.
  refine (χ.excursionTrace.isPseudocharacter_monoidAlgebra_iff d).mpr
    ⟨fun x y ↦ χ.excursionTrace_single_mul_comm x y 1, by simp [← one_def], fun γ ↦ ?_⟩
  have h : (fun g ↦ χ.excursionTrace (single g 1)) ∘ FreeGroup.lift γ =
      χ.comp (ι _ _ (map_one_apply _) q γ) ∘ wordTrace (k := k) (Q := Q) (d := d) :=
    funext fun w ↦ by simp
  have hγ : γ = FreeGroup.lift γ ∘ FreeGroup.of := funext fun i ↦ by simp
  rw [hγ, cycleSum_comp, h, ← map_cycleSum, cycleSum_wordTrace_eq_zero, map_zero]

end CommRing

section Representation

variable {B : Type a} [CommRing B] [Algebra k B]

variable (k q) in
/-- The determinant of the trace function of the excursion character of a homomorphism `ρ` is the
determinant of the representation of the group algebra that `ρ` defines. This is an equality of
polynomial laws. -/
theorem toLaw_toDeterminant_excursionTrace_evalInvariantWord (ρ : Γ →* GL (Fin d) B)
    (hd : IsUnit (d.factorial : B)) :
    ((evalInvariantWord k q ρ).isPseudocharacter_excursionTrace.toDeterminant hd).toLaw =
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

section IsAlgClosed

variable {L : Type a} [Field L] [IsAlgClosed L] [Algebra k L]

variable (k q) in
/-- Over an algebraically closed field `L` of characteristic zero, each `d`-dimensional
pseudocharacter on `L[Γ]` is the trace function of the excursion character of a semisimple
homomorphism from `Γ` to `GL_d(L)`. -/
theorem exists_excursionTrace_evalInvariantWord_eq [CharZero L] {T : L[Γ] →ₗ[L] L}
    (hT : IsPseudocharacter T d) :
    ∃ ρ : Γ →* GL (Fin d) L, (Representation.ofGL ρ).IsSemisimpleRepresentation ∧
      (evalInvariantWord k q ρ).excursionTrace = T := by
  obtain ⟨ρ, hρ, h⟩ := IsPseudocharacter.exists_gl_trace_eq (n := Fin d) (by simpa using hT)
  refine ⟨ρ, hρ, (basis Γ L).ext fun γ ↦ ?_⟩
  simp [h]

/-- **The semisimple class of an excursion character.** Let `L` be an algebraically closed field
of characteristic zero over the commutative ring `k`. Each homomorphism `χ` from the invariant word
algebra of `Γ` and `GL_d` to `L`, for the trivial action of `Q`, is the evaluation at a semisimple
homomorphism from `Γ` to `GL_d(L)`, which is unique up to conjugation. -/
theorem _root_.AlgHom.exists_evalInvariantWord_eq_and_forall_exists_conj [Small.{a} k] [CharZero L]
    (χ : InvariantWordAlgebra (pointsFunctor (H := coordinateHopfAlgebra k d) :
      CommAlgCat.{a} k ⥤ _) (fun _ ↦ (1 : Q →* MulAut _)) (map_one_apply _) q →ₐ[k] L) :
    ∃ ρ : Γ →* GL (Fin d) L, (Representation.ofGL ρ).IsSemisimpleRepresentation ∧
      evalInvariantWord k q ρ = χ ∧
      ∀ σ : Γ →* GL (Fin d) L, (Representation.ofGL σ).IsSemisimpleRepresentation →
        evalInvariantWord k q σ = χ → ∃ p : GL (Fin d) L, ∀ γ, σ γ = p * ρ γ * p⁻¹ := by
  obtain ⟨ρ, hρ, h⟩ :=
    exists_excursionTrace_evalInvariantWord_eq k q χ.isPseudocharacter_excursionTrace
  have hχ := excursionTrace_injective h
  exact ⟨ρ, hρ, hχ, fun σ hσ h' ↦
    (evalInvariantWord_eq_iff_exists_conj_eq hρ hσ).mp (hχ.trans h'.symm)⟩

end IsAlgClosed

section IsReduced

variable {B : Type a} [CommRing B] [IsReduced B] [Algebra k B] [Small.{a} k] [Algebra ℚ B]

variable (k q) in
/-- Let `k` be a commutative ring and `B` a reduced commutative `k`-algebra and `ℚ`-algebra. Each
`d`-dimensional pseudocharacter on `B[Γ]` is the trace function of an excursion character with
values in `B`. -/
theorem exists_excursionTrace_eq {T : B[Γ] →ₗ[B] B} (hT : IsPseudocharacter T d) :
    ∃ χ : InvariantWordAlgebra (pointsFunctor (H := coordinateHopfAlgebra k d) :
      CommAlgCat.{a} k ⥤ _) (fun _ ↦ (1 : Q →* MulAut _)) (map_one_apply _) q →ₐ[k] B,
      χ.excursionTrace = T := by
  -- `B` embeds into the product of the algebraic closures `K p` of its residue fields.
  let K (p : PrimeSpectrum B) := AlgebraicClosure p.asIdeal.ResidueField
  let g (p : PrimeSpectrum B) : B →ₐ[k] K p := IsScalarTower.toAlgHom k B (K p)
  let f : B →ₐ[k] Π p, K p := AlgHom.pi g
  have hf : Function.Injective f := (injective_iff_map_eq_zero f).mpr fun b hb ↦ by
    refine (nilpotent_iff_mem_prime.mpr fun p hp ↦ ?_).eq_zero
    have hbp : algebraMap B (K ⟨p, hp⟩) b = 0 := congrFun hb ⟨p, hp⟩
    rwa [IsScalarTower.algebraMap_apply B p.ResidueField, map_eq_zero,
      Ideal.algebraMap_residueField_eq_zero] at hbp
  obtain ⟨τ, rfl⟩ := ((basis Γ B).constr B).surjective T
  -- Over each `K p` the pseudocharacter comes from a homomorphism `ρ p`.
  have hK (p : PrimeSpectrum B) : CharZero (K p) :=
    charZero_of_injective_ringHom ((algebraMap B (K p)).comp (algebraMap ℚ B)).injective
  choose ρ _ hρ using fun p ↦ exists_excursionTrace_evalInvariantWord_eq k q
    (hT.monoidAlgebraBasis_constr_comp (g p).toRingHom)
  let ev := AlgHom.pi fun p ↦ evalInvariantWord k q (ρ p)
  have hev (γ : Γ) :
      ev (ι _ _ (map_one_apply _) q (fun _ ↦ γ) traceInvariant) = f (τ γ) := funext fun p ↦ by
    simpa [ev, f, evalInvariantWord_ι_traceInvariant, -evalInvariantWord_ι] using
      LinearMap.congr_fun (hρ p) (single γ 1)
  -- The evaluations at the `ρ p` define a map to the image of `B`, because a multiple `N • x` of
  -- each element `x` is a polynomial in the classes of the trace, and `N` is invertible in `B`.
  obtain ⟨χ, hχ⟩ : ev ∈ Set.range fun χ ↦ f.comp χ := by
    rw [AlgHom.range_comp_left_of_injective f hf]
    intro x
    obtain ⟨N, hN, hx⟩ := exists_nsmul_mem_adjoin_range_ι_traceInvariant x
    obtain ⟨b, hb⟩ : N • x ∈ f.range.comap ev := by
      refine Algebra.adjoin_le (Set.range_subset_iff.2 fun γ ↦ ?_) hx
      exact ⟨τ γ, (hev γ).symm⟩
    refine ⟨(N : ℚ)⁻¹ • b, nsmul_right_injective hN ?_⟩
    have hNb : N • (N : ℚ)⁻¹ • b = b := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 hN)]
    exact ((map_nsmul f N _).symm.trans (congrArg f hNb)).trans (hb.trans (map_nsmul ev N x))
  refine ⟨χ, (basis Γ B).ext fun γ ↦ hf ?_⟩
  simpa [-evalInvariantWord_ι, hev] using
    DFunLike.congr_fun hχ (ι _ _ (map_one_apply _) q (fun _ ↦ γ) traceInvariant)

/-- **Excursion characters are pseudocharacters.** Let `k` be a commutative ring and `B` a
reduced commutative `k`-algebra and `ℚ`-algebra, for example an algebraically closed field of
characteristic zero. The trace function is a bijection from the homomorphisms from the invariant
word algebra of `Γ` and `GL_d` to `B`, for the trivial action of `Q`, to the `d`-dimensional
pseudocharacters on `B[Γ]`. -/
def excursionTraceEquiv :
    (InvariantWordAlgebra (pointsFunctor (H := coordinateHopfAlgebra k d) :
      CommAlgCat.{a} k ⥤ _) (fun _ ↦ (1 : Q →* MulAut _)) (map_one_apply _) q →ₐ[k] B) ≃
    {T : B[Γ] →ₗ[B] B // IsPseudocharacter T d} :=
  .ofBijective (fun χ ↦ ⟨χ.excursionTrace, χ.isPseudocharacter_excursionTrace⟩)
    ⟨fun _ _ h ↦ have := HasUniqueDiv.of_module_rat B
      excursionTrace_injective (congrArg Subtype.val h), fun T ↦
      (exists_excursionTrace_eq k q T.property).imp fun _ ↦ Subtype.ext⟩

variable (χ : InvariantWordAlgebra (pointsFunctor (H := coordinateHopfAlgebra k d) :
      CommAlgCat.{a} k ⥤ _) (fun _ ↦ (1 : Q →* MulAut _)) (map_one_apply _) q →ₐ[k] B)

@[simp]
theorem _root_.AlgHom.coe_excursionTraceEquiv_apply :
    (excursionTraceEquiv χ : B[Γ] →ₗ[B] B) = χ.excursionTrace :=
  (rfl)

/-- The excursion character of a pseudocharacter `T` takes the value `T(γ)` at the class of the
trace at `γ`. -/
@[simp]
theorem excursionTraceEquiv_symm_ι_traceInvariant (T : {T : B[Γ] →ₗ[B] B // IsPseudocharacter T d})
    (γ : Γ) :
    (excursionTraceEquiv (k := k) (q := q)).symm T
      (ι _ _ (map_one_apply _) q (fun _ ↦ γ) traceInvariant) = T.val (single γ 1) := by
  obtain ⟨χ, rfl⟩ := (excursionTraceEquiv (k := k) (q := q)).surjective T
  simp

/-- **Excursion characters are determinants.** Let `k` be a commutative ring and `B` a reduced
commutative `k`-algebra and `ℚ`-algebra, for example an algebraically closed field of characteristic
zero. The homomorphisms from the invariant word algebra of `Γ` and `GL_d` to `B`, for the trivial
action of `Q`, are in bijection with the `d`-dimensional determinants on `B[Γ]`. The bijection
preserves the trace. -/
def excursionDeterminantEquiv :
    (InvariantWordAlgebra (pointsFunctor (H := coordinateHopfAlgebra k d) :
      CommAlgCat.{a} k ⥤ _) (fun _ ↦ (1 : Q →* MulAut _)) (map_one_apply _) q →ₐ[k] B) ≃
    Determinant B B[Γ] d :=
  excursionTraceEquiv.trans (Determinant.traceEquiv (.natCast_factorial_of_algebra ℚ d)).symm

/-- The trace of the determinant of an excursion character is its trace function. -/
@[simp]
theorem _root_.AlgHom.trace_excursionDeterminantEquiv :
    (excursionDeterminantEquiv χ).trace = χ.excursionTrace := by
  simp [excursionDeterminantEquiv]

/-- The excursion character of a determinant `D` takes the value of the trace of `D` at `γ` at the
class of the trace at `γ`. -/
@[simp]
theorem excursionDeterminantEquiv_symm_ι_traceInvariant (D : Determinant B B[Γ] d) (γ : Γ) :
    (excursionDeterminantEquiv (k := k) (q := q)).symm D
      (ι _ _ (map_one_apply _) q (fun _ ↦ γ) traceInvariant) = D.trace (single γ 1) := by
  obtain ⟨χ, rfl⟩ := (excursionDeterminantEquiv (k := k) (q := q)).surjective D
  simp

variable (k q) in
/-- The determinant of the excursion character of a homomorphism `ρ` is the determinant of the
representation of the group algebra that `ρ` defines, as a polynomial law. -/
theorem toLaw_excursionDeterminantEquiv_evalInvariantWord (ρ : Γ →* GL (Fin d) B) :
    (excursionDeterminantEquiv (evalInvariantWord k q ρ)).toLaw = (Determinant.algHomDet
      (lift B (Matrix (Fin d) (Fin d) B) Γ ((Units.coeHom _).comp ρ))).toLaw := by
  simpa [excursionDeterminantEquiv] using
    toLaw_toDeterminant_excursionTrace_evalInvariantWord k q ρ _

end IsReduced

section Pseudocharacter

variable {B : Type u} [CommRing B] [IsReduced B] [Algebra k B] [Algebra ℚ B]

/-- **The two notions of pseudocharacter for `GL_d` agree.** Let `k` be a commutative ring and `B`
a reduced commutative `k`-algebra and `ℚ`-algebra, for example a field of characteristic zero. The
pseudocharacters of `Γ` for the group scheme `GL_d`, which are given by invariant functions on
tuples, are in bijection with the `d`-dimensional pseudocharacters on `B[Γ]`, which are given by a
trace function. -/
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

variable (k) in
/-- The trace function of the pseudocharacter for `GL_d` of a homomorphism `ρ` is the trace of the
representation of the group algebra that `ρ` defines. -/
@[simp]
theorem coe_pseudocharacterTraceEquiv_ofHom (ρ : Γ →* GL (Fin d) B) :
    (pseudocharacterTraceEquiv (RelativePseudocharacter.ofHom
      (BialgHom.id k (coordinateHopfAlgebra k d))
        (MonoidHom.comp (pointsMulEquiv (R := k) (A := B) d).symm ρ))).val =
      Matrix.traceLinearMap (Fin d) B B ∘ₗ
        (lift B (Matrix (Fin d) (Fin d) B) Γ ((Units.coeHom _).comp ρ)).toLinearMap := by
  refine (basis Γ B).ext fun γ ↦ ?_
  rw [basis_apply, pseudocharacterTraceEquiv_apply_single, one_mul,
    RelativePseudocharacter.ofHom_apply]
  -- `trans`, because the lemma is about points with values in the object `.of k B`.
  refine (tupleEval_ofPointInvariants 1 _ (.of k B) _).trans <|
    (traceInvariant_apply _ _).trans ?_
  simp

/-- The pseudocharacter for `GL_d` that corresponds to `T` takes the value `T(γ)` at the matrix
trace and `γ`. -/
@[simp]
theorem pseudocharacterTraceEquiv_symm_toAlgHom_traceInvariant
    (T : {T : B[Γ] →ₗ[B] B // IsPseudocharacter T d}) (γ : Γ) :
    ((pseudocharacterTraceEquiv (k := k)).symm T).toAlgHom 1
      (ofPointInvariants (1 : Fin 1 → Unit) traceInvariant) (fun _ ↦ γ) = T.val (single γ 1) := by
  obtain ⟨Θ, rfl⟩ := (pseudocharacterTraceEquiv (k := k)).surjective T
  simp

end Pseudocharacter

end

end TauCeti.GeneralLinear
