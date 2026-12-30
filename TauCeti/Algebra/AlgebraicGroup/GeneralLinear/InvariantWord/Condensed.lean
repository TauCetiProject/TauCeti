/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.InvariantWord.Pseudocharacter
public import TauCeti.Algebra.AlgebraicGroup.InvariantWord.ExcursionFamily.Condensed
public import TauCeti.Algebra.Group.Hom.Conj
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.CondensedFamily
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.InvariantWord.Comparison
import TauCeti.RepresentationTheory.Continuous.FromCharacter
import TauCeti.Topology.Algebra.PointwiseTopology.Basic
import TauCeti.Topology.LocallyConstant.Product

/-!
# Condensed excursion families of the general linear group

Let `k` be a topological ring, for instance `ℤ_ℓ`, let `Γ` be a topological group, and let
`q : Γ →* Q` be a locally constant homomorphism to a group that acts trivially on `GL_d`. An
excursion family for `Γ` and `GL_d` with values in a `k`-algebra is condensed if its functions
`Γⁿ → A` are FG-continuous on compact subsets
(`TauCeti.InvariantWordAlgebra.ExcursionFamily.IsCondensed`). No topology is given on `A`.

For values in a `ℚ`-algebra, one function decides this: an excursion family is condensed if and only
if its trace function `Γ → A` is FG-continuous on compact subsets. The reason is that the traces of
words generate the invariant functions on tuples of matrices up to integer factors. For a semisimple
homomorphism `ρ : Γ →* GL_d(L)`, where `L` is a field of characteristic zero, the same condition on
the trace of `ρ` says that the matrix coefficients of `ρ` are FG-continuous. So the correspondence
between excursion families and semisimple homomorphisms restricts to the condensed objects. Let `L`
be algebraically closed. Then the following sets are in bijection:

* the semisimple condensed homomorphisms `Γ →* GL_d(L)` up to conjugation;
* the condensed excursion families of `Γ` with values in `L`;
* the `d`-dimensional pseudocharacters `T` on `L[Γ]` such that `γ ↦ T(γ)` is FG-continuous on
  compact subsets.

Now let `k` be noetherian and profinite, and let `D` be a finitely generated discretization of the
weakly locally compact group `Γ` (`TauCeti.CrossedCocycle.IsDiscretization`), for an action of `Q`
on `GL_d` that can be nontrivial. For a commutative `ℚ`-algebra `B` over `k`, the condensed
excursion families of `Γ` with values in `B` correspond to the homomorphisms to `B` from the ring of
invariant functions on the scheme of crossed cocycles of `D`. This ring is the ring of functions on
the coarse quotient by conjugation.

## Main definitions

* `TauCeti.GeneralLinear.condensedSemisimpleClassEquiv`: the bijection between conjugacy classes of
  semisimple condensed homomorphisms and condensed excursion families.
* `TauCeti.GeneralLinear.condensedTraceEquiv`: the bijection between condensed excursion families
  and pseudocharacters with the continuity condition.
* `TauCeti.GeneralLinear.condensedEquivCocycleInvariants`: the bijection between condensed excursion
  families and points of the coarse quotient for a discretization.

## Main results

* `TauCeti.GeneralLinear.isCondensed_homEquiv_iff_excursionTrace`: an excursion family with values
  in a `ℚ`-algebra is condensed if and only if its trace function is FG-continuous on compact
  subsets.
* `TauCeti.GeneralLinear.isCondensedFamily_toPoints_iff_trace`: the same criterion for a semisimple
  homomorphism.
* `TauCeti.GeneralLinear.condensedExcursionFamily_comap_bijective`: restriction to a discretization
  is bijective on excursion families with values in a `ℚ`-algebra.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459, Section VIII.1 and Proposition VIII.3.8.
* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), Section 11.
* R. Taylor, *Galois representations associated to Siegel modular forms of low weight*,
  Duke Math. J. 63 (1991), Theorem 1.
-/

public section

noncomputable section

open CategoryTheory TauCeti.HopfAlgebra TauCeti.InvariantWordAlgebra MonoidAlgebra
open scoped MatrixGroups TensorProduct

universe u v w x a

namespace TauCeti

/-- The functor of points of `GL_d` on commutative `k`-algebras. -/
local notation "𝐏[" k ", " d "]" =>
  pointsFunctor (R := k) (H := GeneralLinear.coordinateHopfAlgebra k d)

variable {k : Type u} [CommRing k] [TopologicalSpace k] [IsTopologicalRing k] {Q : Type v} [Group Q]
  {Γ : Type w} [Group Γ] [TopologicalSpace Γ] {q : Γ →* Q} {d : ℕ}

namespace GeneralLinear

section Discretization

variable [CompactSpace k] [T2Space k] [IsNoetherianRing k] [WeaklyLocallyCompactSpace Γ]
  {D : Type x} [Group D] [Group.FG D] {i : D →* Γ}
  {φ : ∀ R, Q →* MulAut (𝐏[k, d].obj R)}
  {hφ : ∀ ⦃R T : CommAlgCat.{u} k⦄ (b : R ⟶ T) (x : Q) (g : 𝐏[k, d].obj R),
    𝐏[k, d].map b (φ R x g) = φ T x (𝐏[k, d].map b g)}
  {B : Type*} [CommRing B] [Algebra k B] [Algebra ℚ B]

/-- **Restriction to a discretization.** Let `k` be a noetherian profinite ring, let `D` be a
finitely generated discretization of `Γ`, and let `B` be a commutative `ℚ`-algebra over `k`.
Restriction is a bijection from the condensed excursion families of `Γ` and `GL_d` with values in
`B` to all excursion families of `D`. This is
`TauCeti.CrossedCocycle.IsDiscretization.excursionFamilyRestrictEquiv` for the cointegral of `GL_d`
over `k ⊗ ℚ`. -/
theorem condensedExcursionFamily_comap_bijective (h : CrossedCocycle.IsDiscretization φ q i)
    (hq : IsLocallyConstant q) :
    Function.Bijective fun Θ : {Θ : ExcursionFamily 𝐏[k, d] φ hφ q B // Θ.IsCondensed} ↦
      (Θ.val.comap i rfl : ExcursionFamily 𝐏[k, d] φ hφ (q.comp i) B) := by
  obtain ⟨l, hl, hl1⟩ := exists_isLeftCointegral_apply_one_eq_one_tensorProduct_rat k d
  have : Module.Flat k (k ⊗[ℤ] ℚ) :=
    IsLocalization.flat _ (Algebra.algebraMapSubmonoid k (nonZeroDivisors ℤ))
  -- `B` is an algebra over `k ⊗ ℚ`, so it is a retract of its base change.
  let f : k ⊗[ℤ] ℚ →ₐ[k] B := Algebra.TensorProduct.lift (Algebra.ofId k B)
    ((Algebra.ofId ℚ B).restrictScalars ℤ) fun _ _ ↦ .all _ _
  have hB : Function.LeftInverse (Algebra.TensorProduct.lift f (.id k B) fun _ _ ↦ .all _ _)
      (Algebra.TensorProduct.includeRight : B →ₐ[k] (k ⊗[ℤ] ℚ) ⊗[k] B) := fun b ↦ by simp
  exact funext (h.excursionFamilyRestrictEquiv_apply hq hl hl1 hB.injective) ▸
    (h.excursionFamilyRestrictEquiv hq hl hl1 hB.injective).bijective

/-- **Condensed excursion families are points of the coarse quotient.** Let `k` be a noetherian
profinite ring, let `D` be a finitely generated discretization of `Γ`, and let `B` be a commutative
`ℚ`-algebra over `k`. The condensed excursion families of `Γ` and `GL_d` with values in `B`
correspond to the homomorphisms to `B` from the ring of invariant functions on the crossed cocycles
of `D`. The group `Q` can act nontrivially on `GL_d`. -/
def condensedEquivCocycleInvariants (h : CrossedCocycle.IsDiscretization φ q i)
    (hq : IsLocallyConstant q) :
    {Θ : ExcursionFamily 𝐏[k, d] φ hφ q B // Θ.IsCondensed} ≃
      (cocycleInvariants 𝐏[k, d] φ hφ (q.comp i) →ₐ[k] B) :=
  (Equiv.ofBijective _ (condensedExcursionFamily_comap_bijective h hq)).trans <|
    ExcursionFamily.homEquiv.symm.trans
      (Equiv.ofBijective _ (comp_cocycleComparison_bijective φ hφ (q.comp i) B)).symm

/-- The point of the coarse quotient of a condensed excursion family `Θ` is determined by the
restriction of `Θ` to `D`, as a homomorphism from the invariant word algebra of `D`. -/
@[simp]
theorem condensedEquivCocycleInvariants_apply_cocycleComparison
    (h : CrossedCocycle.IsDiscretization φ q i) (hq : IsLocallyConstant q)
    (Θ : {Θ : ExcursionFamily 𝐏[k, d] φ hφ q B // Θ.IsCondensed})
    (x : InvariantWordAlgebra 𝐏[k, d] φ hφ (q.comp i)) :
    condensedEquivCocycleInvariants h hq Θ (cocycleComparison _ φ hφ (q.comp i) x) =
      ExcursionFamily.homEquiv.symm (Θ.val.comap i rfl) x :=
  DFunLike.congr_fun ((Equiv.ofBijective _ (comp_cocycleComparison_bijective φ hφ
    (q.comp i) B)).apply_symm_apply (ExcursionFamily.homEquiv.symm (Θ.val.comap i rfl))) x

/-- If `Θ` is the excursion family of a crossed cocycle `c` of `Γ`, then the point of the coarse
quotient is the evaluation of invariant functions at the restriction of `c` to `D`. -/
theorem condensedEquivCocycleInvariants_apply_of_eq_ofCocycle {B : Type u} [CommRing B]
    [Algebra k B] [Algebra ℚ B] (h : CrossedCocycle.IsDiscretization φ q i)
    (hq : IsLocallyConstant q) {Θ : {Θ : ExcursionFamily 𝐏[k, d] φ hφ q B // Θ.IsCondensed}}
    {c : CrossedCocycle ((φ (.of k B)).comp q)} (hc : Θ.val = ExcursionFamily.ofCocycle c)
    (F : cocycleInvariants 𝐏[k, d] φ hφ (q.comp i)) :
    condensedEquivCocycleInvariants h hq Θ F = F.val (.of k B) (c.comapOfEq i rfl) := by
  -- The evaluation at the restriction of `c` to `D`.
  let ev : cocycleInvariants 𝐏[k, d] φ hφ (q.comp i) →ₐ[k] B :=
    ((Pi.evalAlgHom k (fun _ : CrossedCocycle ((φ (.of k B)).comp (q.comp i)) ↦ B)
      (c.comapOfEq i rfl)).comp (Pi.evalAlgHom k _ (CommAlgCat.of k B))).comp
        (cocycleInvariants 𝐏[k, d] φ hφ (q.comp i)).val
  suffices condensedEquivCocycleInvariants h hq Θ = ev from DFunLike.congr_fun this F
  refine (comp_cocycleComparison_bijective φ hφ (q.comp i) B).injective (AlgHom.ext fun x ↦ ?_)
  have hΘ : ExcursionFamily.homEquiv.symm (Θ.val.comap i rfl) =
      evalCocycle (c.comapOfEq i rfl) := by
    rw [hc, ExcursionFamily.comap_ofCocycle]
    exact ExcursionFamily.homEquiv_symm_ofCocycle (R := .of k B) (c.comapOfEq i rfl)
  exact (condensedEquivCocycleInvariants_apply_cocycleComparison h hq _ x).trans <|
    (DFunLike.congr_fun hΘ x).trans (evalCocycle_apply _ x)

end Discretization

variable [IsTopologicalGroup Γ]

/-- **The trace decides whether an excursion family of `GL_d` is condensed.** Let the action on
`GL_d` be trivial, let `q` be locally constant, and let `χ` be a homomorphism from the invariant
word algebra to a `ℚ`-algebra. The excursion family of `χ` is condensed if and only if
`γ ↦ χ(tr γ)` is FG-continuous on compact subsets of `Γ`. -/
theorem isCondensed_homEquiv_iff_excursionTrace [Small.{a} k] (hq : IsLocallyConstant q)
    {B : Type*} [Ring B] [Algebra k B] [Algebra ℚ B]
    (χ : InvariantWordAlgebra (𝐏[k, d] : CommAlgCat.{a} k ⥤ _) (fun _ ↦ (1 : Q →* MulAut _))
      (map_one_apply _) q →ₐ[k] B) :
    (ExcursionFamily.homEquiv χ).IsCondensed ↔
      FGContinuousOnCompacts k fun γ ↦ χ.excursionTrace (single γ 1) := by
  simp only [ExcursionFamily.isCondensed_iff, ExcursionFamily.homEquiv_toAlgHom_apply,
    AlgHom.excursionTrace_single, one_mul]
  refine ⟨fun h ↦ (h 1 traceInvariant).comp (g := fun γ _ ↦ γ) (by fun_prop), fun h n f ↦ ?_⟩
  -- The traces of words have FG-continuous values, hence so do the polynomials in them.
  have hS : ∀ g ∈ Algebra.adjoin k (Set.range (wordTrace (Q := Q) (n := n))),
      FGContinuousOnCompacts k fun γ : Fin n → Γ ↦ χ (ι _ _ (map_one_apply _) q γ g) := by
    intro g hg
    induction hg using Algebra.adjoin_induction with
    | mem g hg =>
      obtain ⟨w, rfl⟩ := hg
      simpa using h.comp (FreeGroup.continuous_lift_apply w)
    | algebraMap r => simpa using .const _
    | add g g' _ _ hg hg' => simpa using hg.add hg'
    | mul g g' _ _ hg hg' => simpa using hg.mul hg'
  -- On the component `s`, a multiple `N s • f` is a polynomial in the traces of words.
  choose N hN g hg e using fun s ↦ exists_mem_adjoin_range_wordTrace_nsmul_eq f s
  have hf (γ : Fin n → Γ) : χ (ι _ _ (map_one_apply _) q γ f) =
      (N (q ∘ γ) : ℚ)⁻¹ • χ (ι _ _ (map_one_apply _) q γ (g (q ∘ γ))) := by
    have h' := (ExcursionFamily.homEquiv χ).toAlgHom_apply_eq_of_forall (γ := γ)
      (f := N (q ∘ γ) • f) (h := g (q ∘ γ)) (e (q ∘ γ))
    rw [ExcursionFamily.homEquiv_toAlgHom_apply, ExcursionFamily.homEquiv_toAlgHom_apply] at h'
    rw [← h', map_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ,
      inv_smul_smul₀ (Nat.cast_ne_zero.2 (hN _))]
  simp only [hf]
  exact hq.comp_left.fgContinuousOnCompacts_apply
    (F := fun s γ ↦ (N s : ℚ)⁻¹ • χ (ι _ _ (map_one_apply _) q γ (g s))) fun s ↦
      (hS _ (hg s)).map (DistribSMul.toLinearMap k B ((N s : ℚ)⁻¹))

section Homomorphism

omit [TopologicalSpace k] [IsTopologicalRing k] [TopologicalSpace Γ] [IsTopologicalGroup Γ] in
/-- The excursion family of the evaluation at `ρ` is the excursion family of `ρ`, as a crossed
cocycle for the trivial action. -/
theorem homEquiv_evalInvariantWord {A : Type a} [CommRing A] [Algebra k A]
    (ρ : Γ →* GL (Fin d) A) :
    ExcursionFamily.homEquiv (evalInvariantWord k q ρ) =
      ExcursionFamily.ofCocycle (R := .of k A)
        (.ofMonoidHom (toPoints k ρ) fun _ _ ↦ rfl) :=
  ExcursionFamily.homEquiv.symm.injective <| (Equiv.symm_apply_apply _ _).trans <|
    (evalInvariantWord_eq_evalOfMonoidHom q ρ).trans <|
      (evalCocycle_ofMonoidHom (toPoints k ρ) _).symm.trans
        (ExcursionFamily.homEquiv_symm_ofCocycle _).symm

/-- A homomorphism `Γ →* GL_d(A)` is a condensed family of points of `GL_d` if and only if its
matrix coefficients are FG-continuous on compact subsets. The entries of the inverse matrix need no
condition, because `Γ` is a topological group. -/
theorem isCondensedFamily_toPoints_iff_forall_apply {A : Type u} [CommRing A] [Algebra k A]
    {ρ : Γ →* GL (Fin d) A} :
    IsCondensedFamily (R := k) (H := coordinateHopfAlgebra k d) (A := A) (toPoints k ρ) ↔
      ∀ i j, FGContinuousOnCompacts k fun γ ↦ (ρ γ).val i j := by
  -- The homomorphism `toPoints k ρ`, with the group of points as its target.
  let g : Γ →* WithConv (coordinateHopfAlgebra k d →ₐ[k] A) :=
    (pointsMulEquiv d).symm.toMonoidHom.comp ρ
  have hg : ⇑(toPoints k ρ) = g := funext fun γ ↦ toPoints_apply ρ γ
  rw [hg]
  refine (isCondensedFamily_monoidHom_iff_forall_apply (f := .id k _)
    Function.surjective_id (g := g)).trans ?_
  simp [g]

/-- A semisimple homomorphism to `GL_d` over a field of characteristic zero is a condensed family of
points if and only if its trace is FG-continuous on compact subsets. This fails without
semisimplicity: the trace of a unipotent representation is constant. -/
theorem isCondensedFamily_toPoints_iff_trace {L : Type u} [Field L] [CharZero L] [Algebra k L]
    {ρ : Γ →* GL (Fin d) L} (hρ : (Representation.ofGL ρ).IsSemisimpleRepresentation) :
    IsCondensedFamily (R := k) (H := coordinateHopfAlgebra k d) (A := L) (toPoints k ρ) ↔
      FGContinuousOnCompacts k fun γ ↦ (ρ γ).val.trace :=
  have := hρ
  isCondensedFamily_toPoints_iff_forall_apply.trans ρ.forall_fgContinuousOnCompacts_apply_iff_trace

/-- The excursion family of a semisimple homomorphism to `GL_d` over a field of characteristic zero
is condensed if and only if the homomorphism is. -/
theorem isCondensed_homEquiv_evalInvariantWord_iff {L : Type u} [Field L] [CharZero L] [Algebra k L]
    (hq : IsLocallyConstant q) {ρ : Γ →* GL (Fin d) L}
    (hρ : (Representation.ofGL ρ).IsSemisimpleRepresentation) :
    (ExcursionFamily.homEquiv (evalInvariantWord k q ρ)).IsCondensed ↔
      IsCondensedFamily (R := k) (H := coordinateHopfAlgebra k d) (A := L) (toPoints k ρ) := by
  rw [isCondensed_homEquiv_iff_excursionTrace hq, isCondensedFamily_toPoints_iff_trace hρ]
  simp [-evalInvariantWord_ι]

end Homomorphism

section Classification

variable {L : Type u} [Field L] [IsAlgClosed L] [CharZero L] [Algebra k L]

omit [IsAlgClosed L] [CharZero L] [TopologicalSpace k] [IsTopologicalRing k] [TopologicalSpace Γ]
  [IsTopologicalGroup Γ] in
private theorem evalInvariantWord_eq_iff_monoidHomConjSetoid {ρ σ : Γ →* GL (Fin d) L}
    (hρ : (Representation.ofGL ρ).IsSemisimpleRepresentation)
    (hσ : (Representation.ofGL σ).IsSemisimpleRepresentation) :
    evalInvariantWord k q ρ = evalInvariantWord k q σ ↔
      monoidHomConjSetoid Γ (GL (Fin d) L) ρ σ :=
  (evalInvariantWord_eq_iff_exists_conj_eq hρ hσ).trans <|
    (exists_congr fun _ ↦ forall_congr' fun _ ↦ eq_comm).trans monoidHomConjSetoid_iff.symm

/-- **Semisimple condensed homomorphisms up to conjugation are condensed excursion families.** Let
`L` be an algebraically closed field of characteristic zero over `k`, and let `q : Γ →* Q` be
locally constant, with trivial action of `Q` on `GL_d`. The class of `ρ` corresponds to the
excursion family of the evaluation at `ρ`. -/
def condensedSemisimpleClassEquiv (hq : IsLocallyConstant q) :
    Quotient ((monoidHomConjSetoid Γ (GL (Fin d) L)).comap
      (Subtype.val : {ρ : Γ →* GL (Fin d) L // (Representation.ofGL ρ).IsSemisimpleRepresentation ∧
        IsCondensedFamily (R := k) (H := coordinateHopfAlgebra k d) (A := L) (toPoints k ρ)} → _)) ≃
      {Θ : ExcursionFamily 𝐏[k, d] (fun _ ↦ (1 : Q →* MulAut _)) (map_one_apply _) q L //
        Θ.IsCondensed} :=
  .ofBijective
    (Quotient.lift (fun ρ ↦ ⟨ExcursionFamily.homEquiv (evalInvariantWord k q ρ.val),
      (isCondensed_homEquiv_evalInvariantWord_iff hq ρ.property.1).2 ρ.property.2⟩)
      fun ρ σ h ↦ Subtype.ext <| congrArg ExcursionFamily.homEquiv <|
        (evalInvariantWord_eq_iff_monoidHomConjSetoid ρ.property.1 σ.property.1).2 h) <| by
    refine ⟨?_, fun Θ ↦ ?_⟩
    · rintro ⟨ρ⟩ ⟨σ⟩ h
      exact Quotient.sound <|
        (evalInvariantWord_eq_iff_monoidHomConjSetoid ρ.property.1 σ.property.1).1
          (ExcursionFamily.homEquiv.injective (congrArg Subtype.val h))
    · obtain ⟨ρ, hρ, h, -⟩ := AlgHom.exists_evalInvariantWord_eq_and_forall_exists_conj
        (ExcursionFamily.homEquiv.symm Θ.val)
      have hΘ : ExcursionFamily.homEquiv (evalInvariantWord k q ρ) = Θ.val := by
        rw [h, Equiv.apply_symm_apply]
      exact ⟨⟦⟨ρ, hρ, (isCondensed_homEquiv_evalInvariantWord_iff hq hρ).1
        (hΘ ▸ Θ.property)⟩⟧, Subtype.ext hΘ⟩

@[simp]
theorem condensedSemisimpleClassEquiv_mk (hq : IsLocallyConstant q)
    (ρ : {ρ : Γ →* GL (Fin d) L // (Representation.ofGL ρ).IsSemisimpleRepresentation ∧
      IsCondensedFamily (R := k) (H := coordinateHopfAlgebra k d) (A := L) (toPoints k ρ)}) :
    (condensedSemisimpleClassEquiv hq (Quotient.mk _ ρ)).val =
      ExcursionFamily.homEquiv (evalInvariantWord k q ρ.val) :=
  (rfl)

end Classification

section Trace

variable {B : Type a} [CommRing B] [IsReduced B] [Algebra k B] [Algebra ℚ B] [Small.{a} k]

/-- **Condensed excursion families of `GL_d` are continuous pseudocharacters.** For a reduced
commutative `ℚ`-algebra `B` over `k`, the trace function is a bijection from the condensed excursion
families with values in `B` to the `d`-dimensional pseudocharacters on `B[Γ]` whose restriction to
`Γ` is FG-continuous on compact subsets. The action of `Q` on `GL_d` is trivial, and `q : Γ →* Q` is
locally constant. -/
def condensedTraceEquiv (hq : IsLocallyConstant q) :
    {Θ : ExcursionFamily (𝐏[k, d] : CommAlgCat.{a} k ⥤ _) (fun _ ↦ (1 : Q →* MulAut _))
      (map_one_apply _) q B // Θ.IsCondensed} ≃
      {T : B[Γ] →ₗ[B] B // IsPseudocharacter T d ∧
        FGContinuousOnCompacts k fun γ ↦ T (single γ 1)} :=
  ((ExcursionFamily.homEquiv.symm.trans excursionTraceEquiv).subtypeEquiv
    (q := fun T ↦ FGContinuousOnCompacts k fun γ ↦ T.val (single γ 1)) fun Θ ↦ by
      rw [Equiv.trans_apply, AlgHom.coe_excursionTraceEquiv_apply,
        ← isCondensed_homEquiv_iff_excursionTrace hq, Equiv.apply_symm_apply]).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter _ fun T : B[Γ] →ₗ[B] B ↦
      FGContinuousOnCompacts k fun γ ↦ T (single γ 1))

@[simp]
theorem coe_condensedTraceEquiv_apply (hq : IsLocallyConstant q)
    (Θ : {Θ : ExcursionFamily (𝐏[k, d] : CommAlgCat.{a} k ⥤ _) (fun _ ↦ (1 : Q →* MulAut _))
      (map_one_apply _) q B // Θ.IsCondensed}) :
    (condensedTraceEquiv hq Θ).val = (ExcursionFamily.homEquiv.symm Θ.val).excursionTrace :=
  AlgHom.coe_excursionTraceEquiv_apply _

end Trace

end GeneralLinear

end TauCeti
