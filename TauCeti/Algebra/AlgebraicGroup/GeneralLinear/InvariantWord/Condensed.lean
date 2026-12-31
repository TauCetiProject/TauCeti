/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.InvariantWord.Pseudocharacter
public import TauCeti.Algebra.AlgebraicGroup.InvariantWord.ExcursionFamily.Condensed
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.CondensedFamily
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.InvariantWord.Comparison
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.LinearlyReductive.Cointegral
import TauCeti.Algebra.Module.Rat
import TauCeti.Data.Setoid.Basic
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
if its trace function `Γ → A` is FG-continuous on compact subsets. The reason is that, on each fixed
component of the space of tuples in `GL_d ⋊ Q`, the traces of words generate the invariant functions
up to integer factors. For a semisimple homomorphism `ρ : Γ →* GL_d(L)`, where `L` is a field of
characteristic zero, the same condition on the trace of `ρ` says that the matrix coefficients of `ρ`
are FG-continuous on compact subsets. So the correspondence between excursion families and
semisimple homomorphisms restricts to the condensed objects. Let `L` be algebraically closed. Then
the following sets are in bijection:

* the semisimple condensed homomorphisms `Γ →* GL_d(L)` up to conjugation;
* the condensed excursion families of `Γ` with values in `L`;
* the `d`-dimensional pseudocharacters `T` on `L[Γ]` such that `γ ↦ T(γ)` is FG-continuous on
  compact subsets.

Now let `k` be noetherian and profinite, and let `D` be a finitely generated group that is a
discretization of a weakly locally compact monoid `Γ` (`TauCeti.CrossedCocycle.IsDiscretization`),
for an action of `Q` on `GL_d` that can be nontrivial. The condensed excursion families of `Γ` with
values in a torsion-free ring over `k` correspond to all excursion families of `D`. For a
`ℚ`-algebra `B` over `k`, they also correspond to the homomorphisms to `B` from the ring of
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
* `TauCeti.GeneralLinear.isCondensed_homEquiv_evalInvariantWord_iff`: the excursion family of a
  semisimple homomorphism is condensed if and only if the homomorphism is.
* `TauCeti.GeneralLinear.condensedExcursionFamily_comap_bijective`: restriction to a discretization
  is a bijection from the condensed excursion families of `Γ` to all excursion families of `D`, for
  values in a torsion-free ring.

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
open scoped MatrixGroups TensorProduct nonZeroDivisors

universe u v w x a

namespace TauCeti

/-- The functor of points of `GL_d` on commutative `k`-algebras. -/
local notation "𝐏[" k ", " d "]" =>
  pointsFunctor (R := k) (H := GeneralLinear.coordinateHopfAlgebra k d)

variable {k : Type u} [CommRing k] [TopologicalSpace k] [IsTopologicalRing k] {Q : Type v} [Group Q]
  {d : ℕ}

namespace GeneralLinear

section Discretization

variable {Γ : Type w} [Monoid Γ] [TopologicalSpace Γ] {q : Γ →* Q} [CompactSpace k] [T2Space k]
  [IsNoetherianRing k] [WeaklyLocallyCompactSpace Γ] {D : Type x} [Group D] [Group.FG D]
  {i : D →* Γ} {φ : ∀ R, Q →* MulAut (𝐏[k, d].obj R)}
  {hφ : ∀ ⦃R T : CommAlgCat.{u} k⦄ (b : R ⟶ T) (x : Q) (g : 𝐏[k, d].obj R),
    𝐏[k, d].map b (φ R x g) = φ T x (𝐏[k, d].map b g)}

/-- **Restriction to a discretization.** Let `k` be a noetherian profinite ring, let `D` be a
finitely generated group that is a discretization of the weakly locally compact monoid `Γ`, let `q`
be locally constant, and let `B` be a torsion-free ring over `k`, for example `ℤ_ℓ` or a
`ℚ`-algebra. Restriction is a bijection from the condensed excursion families of `Γ` and `GL_d` with
values in `B` to all excursion families of `D`. This is
`TauCeti.CrossedCocycle.IsDiscretization.excursionFamilyRestrictEquiv` for the cointegral of `GL_d`
over `k ⊗ ℚ`. -/
theorem condensedExcursionFamily_comap_bijective {B : Type*} [Semiring B] [Algebra k B]
    [HasUniqueDiv B] (h : CrossedCocycle.IsDiscretization φ q i) (hq : IsLocallyConstant q) :
    Function.Bijective fun Θ : {Θ : ExcursionFamily 𝐏[k, d] φ hφ q B // Θ.IsCondensed} ↦
      (Θ.val.comap i rfl : ExcursionFamily 𝐏[k, d] φ hφ (q.comp i) B) := by
  let _ : Ring B := Algebra.semiringToRing k
  obtain ⟨l, hl, hl1⟩ := exists_isLeftCointegral_apply_one_eq_one_tensorProduct_rat k d
  -- `k ⊗ ℚ` is the localization of `k` at the nonzero integers, which are regular on `B`.
  let M := Algebra.algebraMapSubmonoid k ℤ⁰
  have : Module.Flat k (k ⊗[ℤ] ℚ) := IsLocalization.flat _ M
  have hB : Function.Injective
      (Algebra.TensorProduct.includeRight : B →ₐ[k] (k ⊗[ℤ] ℚ) ⊗[k] B) := by
    rw [show ⇑(Algebra.TensorProduct.includeRight : B →ₐ[k] (k ⊗[ℤ] ℚ) ⊗[k] B) =
        TensorProduct.mk k (k ⊗[ℤ] ℚ) B 1 from funext fun b ↦
      (Algebra.TensorProduct.includeRight_apply b).trans (TensorProduct.mk_apply 1 b).symm]
    refine (IsLocalizedModule.injective_iff_isRegular M (TensorProduct.mk k (k ⊗[ℤ] ℚ) B 1)).2 ?_
    rintro ⟨_, n, hn, rfl⟩ x y hxy
    exact smul_right_injective B (nonZeroDivisors.ne_zero hn) <| by
      simpa only [Submonoid.smul_def, algebraMap_smul] using hxy
  exact funext (h.excursionFamilyRestrictEquiv_apply hq hl hl1 hB) ▸
    (h.excursionFamilyRestrictEquiv hq hl hl1 hB).bijective

variable {B : Type*} [Semiring B] [Algebra k B] [Algebra ℚ B]

/-- **Condensed excursion families are points of the coarse quotient.** Let `k` be a noetherian
profinite ring, let `D` be a finitely generated group that is a discretization of the weakly locally
compact monoid `Γ`, let `q` be locally constant, and let `B` be a `ℚ`-algebra over `k`, not
necessarily commutative. The condensed excursion families of `Γ` and `GL_d` with values in `B`
correspond to the homomorphisms to `B` from the ring of invariant functions on the crossed cocycles
of `D`. The group `Q` can act nontrivially on `GL_d`. -/
def condensedEquivCocycleInvariants (h : CrossedCocycle.IsDiscretization φ q i)
    (hq : IsLocallyConstant q) :
    {Θ : ExcursionFamily 𝐏[k, d] φ hφ q B // Θ.IsCondensed} ≃
      (cocycleInvariants 𝐏[k, d] φ hφ (q.comp i) →ₐ[k] B) :=
  let _ : Ring B := Algebra.semiringToRing k
  have := HasUniqueDiv.of_module_rat B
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
      ExcursionFamily.homEquiv.symm (Θ.val.comap i rfl) x := by
  rw [condensedEquivCocycleInvariants, Equiv.trans_apply, Equiv.trans_apply,
    Equiv.ofBijective_apply]
  exact DFunLike.congr_fun (Equiv.ofBijective_apply_symm_apply _
    (comp_cocycleComparison_bijective φ hφ (q.comp i) B) _) x

/-- The condensed excursion family of a point `χ` of the coarse quotient restricts to the excursion
family of `D` that `χ` defines through the comparison. -/
@[simp]
theorem comap_condensedEquivCocycleInvariants_symm
    (h : CrossedCocycle.IsDiscretization φ q i) (hq : IsLocallyConstant q)
    (χ : cocycleInvariants 𝐏[k, d] φ hφ (q.comp i) →ₐ[k] B) :
    ((condensedEquivCocycleInvariants h hq).symm χ).val.comap i rfl =
      ExcursionFamily.homEquiv (χ.comp (cocycleComparison _ φ hφ (q.comp i))) := by
  obtain ⟨Θ, rfl⟩ := (condensedEquivCocycleInvariants h hq).surjective χ
  rw [Equiv.symm_apply_apply, ← Equiv.symm_apply_eq]
  exact AlgHom.ext fun x ↦ (condensedEquivCocycleInvariants_apply_cocycleComparison h hq Θ x).symm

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
  -- By definition, `ev` is this evaluation.
  have hev (F) : ev F = F.val (.of k B) (c.comapOfEq i rfl) := rfl
  suffices condensedEquivCocycleInvariants h hq Θ = ev by rw [this, hev]
  refine (comp_cocycleComparison_bijective φ hφ (q.comp i) B).injective (AlgHom.ext fun x ↦ ?_)
  have hΘ : ExcursionFamily.homEquiv.symm (Θ.val.comap i rfl) =
      evalCocycle (c.comapOfEq i rfl) := by
    rw [hc, ExcursionFamily.comap_ofCocycle]
    exact ExcursionFamily.homEquiv_symm_ofCocycle (R := .of k B) (c.comapOfEq i rfl)
  exact (condensedEquivCocycleInvariants_apply_cocycleComparison h hq _ x).trans <|
    (DFunLike.congr_fun hΘ x).trans <| (evalCocycle_apply _ x).trans (hev _).symm

end Discretization

variable {Γ : Type w} [Group Γ] [TopologicalSpace Γ] {q : Γ →* Q}

/-- **The trace decides whether an excursion family of `GL_d` is condensed.** Let the action on
`GL_d` be trivial, let `q` be locally constant, and let `χ` be a homomorphism from the invariant
word algebra to a `ℚ`-algebra. The excursion family of `χ` is condensed if and only if
`γ ↦ χ(tr γ)` is FG-continuous on compact subsets of `Γ`. -/
theorem isCondensed_homEquiv_iff_excursionTrace [IsTopologicalGroup Γ] [Small.{a} k]
    (hq : IsLocallyConstant q) {B : Type*} [Semiring B] [Algebra k B] [Algebra ℚ B]
    (χ : InvariantWordAlgebra (𝐏[k, d] : CommAlgCat.{a} k ⥤ _) (fun _ ↦ (1 : Q →* MulAut _))
      (map_one_apply _) q →ₐ[k] B) :
    (ExcursionFamily.homEquiv χ).IsCondensed ↔
      FGContinuousOnCompacts k fun γ ↦ χ.excursionTrace (single γ 1) := by
  let _ : Ring B := Algebra.semiringToRing k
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
    rw [← h', map_nsmul, map_nsmul, inv_natCast_smul_nsmul (hN _)]
  simp only [hf]
  exact hq.comp_left.fgContinuousOnCompacts_apply
    (F := fun s γ ↦ (N s : ℚ)⁻¹ • χ (ι _ _ (map_one_apply _) q γ (g s))) fun s ↦
      (hS _ (hg s)).map (DistribSMul.toLinearMap k B ((N s : ℚ)⁻¹))

/-- Let `q` be locally constant. The excursion family of a semisimple homomorphism to `GL_d` over a
field of characteristic zero is condensed if and only if the homomorphism is. -/
theorem isCondensed_homEquiv_evalInvariantWord_iff [ContinuousInv Γ] [ContinuousConstSMul Γᵐᵒᵖ Γ]
    [Small.{a} k] {L : Type a} [Field L] [CharZero L] [Algebra k L] (hq : IsLocallyConstant q)
    {ρ : Γ →* GL (Fin d) L}
    (hρ : (Representation.ofGL ρ).IsSemisimpleRepresentation) :
    (ExcursionFamily.homEquiv (evalInvariantWord k q ρ)).IsCondensed ↔
      IsCondensedFamily (R := k) (H := coordinateHopfAlgebra k d) (A := L) (toPoints k ρ) := by
  refine ⟨fun h ↦ (isCondensedFamily_toPoints_iff_trace hρ).2 ?_, fun h ↦ ?_⟩
  · -- The trace of `ρ` is the value of the excursion family at the trace of the first matrix.
    simpa [evalInvariantWord_ι_traceInvariant, -evalInvariantWord_ι] using
      (ExcursionFamily.isCondensed_iff.1 h 1 traceInvariant).comp (g := fun γ _ ↦ γ) (by fun_prop)
  · have : Small.{a} (coordinateHopfAlgebra k d) := Algebra.FiniteType.small (R := k)
    rw [ρ.homEquiv_evalInvariantWord]
    exact ExcursionFamily.isCondensed_ofCocycle hq <|
      (congrArg IsCondensedFamily (funext (CrossedCocycle.ofMonoidHom_apply _ _))).mpr h

section Classification

variable [ContinuousInv Γ] [ContinuousConstSMul Γᵐᵒᵖ Γ] [Small.{a} k] {L : Type a} [Field L]
  [IsAlgClosed L] [CharZero L] [Algebra k L]

/-- **Semisimple condensed homomorphisms up to conjugation are condensed excursion families.** Let
`L` be an algebraically closed field of characteristic zero over `k`, and let `q : Γ →* Q` be
locally constant, with trivial action of `Q` on `GL_d`. The class of `ρ` corresponds to the
excursion family of the evaluation at `ρ`. -/
def condensedSemisimpleClassEquiv (hq : IsLocallyConstant q) :
    Quotient ((monoidHomConjSetoid Γ (GL (Fin d) L)).comap
      (Subtype.val : {ρ : Γ →* GL (Fin d) L // (Representation.ofGL ρ).IsSemisimpleRepresentation ∧
        IsCondensedFamily (R := k) (H := coordinateHopfAlgebra k d) (A := L) (toPoints k ρ)} → _)) ≃
      {Θ : ExcursionFamily (𝐏[k, d] : CommAlgCat.{a} k ⥤ _) (fun _ ↦ (1 : Q →* MulAut _))
        (map_one_apply _) q L // Θ.IsCondensed} :=
  Setoid.surjectiveKerEqEquiv _
    ⟨fun ρ ↦ ⟨ExcursionFamily.homEquiv (evalInvariantWord k q ρ.val),
      (isCondensed_homEquiv_evalInvariantWord_iff hq ρ.property.1).2 ρ.property.2⟩, fun Θ ↦ by
        obtain ⟨ρ, hρ, h, -⟩ := AlgHom.exists_evalInvariantWord_eq_and_forall_exists_conj
          (ExcursionFamily.homEquiv.symm Θ.val)
        have hΘ : ExcursionFamily.homEquiv (evalInvariantWord k q ρ) = Θ.val := by
          rw [h, Equiv.apply_symm_apply]
        exact ⟨⟨ρ, hρ, (isCondensed_homEquiv_evalInvariantWord_iff hq hρ).1 (hΘ ▸ Θ.property)⟩,
          Subtype.ext hΘ⟩,
      Setoid.ext fun ρ σ ↦ by
        rw [Setoid.ker_def, Subtype.ext_iff, Equiv.apply_eq_iff_eq, Setoid.comap_rel,
          evalInvariantWord_eq_iff_monoidHomConjSetoid ρ.property.1 σ.property.1]⟩

@[simp]
theorem condensedSemisimpleClassEquiv_mk (hq : IsLocallyConstant q)
    (ρ : {ρ : Γ →* GL (Fin d) L // (Representation.ofGL ρ).IsSemisimpleRepresentation ∧
      IsCondensedFamily (R := k) (H := coordinateHopfAlgebra k d) (A := L) (toPoints k ρ)}) :
    (condensedSemisimpleClassEquiv hq (Quotient.mk _ ρ)).val =
      ExcursionFamily.homEquiv (evalInvariantWord k q ρ.val) :=
  congrArg Subtype.val (Setoid.surjectiveKerEqEquiv_apply_mk ..)

end Classification

section Trace

variable [IsTopologicalGroup Γ] {B : Type a} [CommRing B] [IsReduced B] [Algebra k B] [Algebra ℚ B]
  [Small.{a} k]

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
    (condensedTraceEquiv hq Θ).val = (ExcursionFamily.homEquiv.symm Θ.val).excursionTrace := by
  simp only [condensedTraceEquiv, Equiv.trans_apply, Equiv.subtypeEquiv_apply,
    Equiv.subtypeSubtypeEquivSubtypeInter_apply_coe, AlgHom.coe_excursionTraceEquiv_apply]

/-- The condensed excursion family of a pseudocharacter `T` has the value `T(γ)` at the trace and
`γ`. -/
@[simp]
theorem condensedTraceEquiv_symm_apply_traceInvariant (hq : IsLocallyConstant q)
    (T : {T : B[Γ] →ₗ[B] B // IsPseudocharacter T d ∧
      FGContinuousOnCompacts k fun γ ↦ T (single γ 1)}) (γ : Γ) :
    ((condensedTraceEquiv (k := k) hq).symm T).val.toAlgHom 1 traceInvariant (fun _ ↦ γ) =
      T.val (single γ 1) := by
  obtain ⟨Θ, rfl⟩ := (condensedTraceEquiv (k := k) hq).surjective T
  rw [Equiv.symm_apply_apply, coe_condensedTraceEquiv_apply, AlgHom.excursionTrace_single, one_mul,
    ExcursionFamily.homEquiv_symm_ι]

end Trace

end GeneralLinear

end TauCeti
