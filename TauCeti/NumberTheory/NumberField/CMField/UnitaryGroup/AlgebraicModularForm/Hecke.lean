/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke

/-!
# Split Hecke operators in algebraic modular form coordinates

At a split place, a local coset representative gives a finite adelic translate. After multiplying
an adelic class representative by this translate, the resulting point lies in another class.
In evaluating the Hecke operator, the rational factor of this transition acts on the coefficient
vector at that other class. The right level factor acts trivially. This is the coordinate
formula used to compare a scaled Hecke operator with operators on lattices of coefficient vectors.

The normalization and transition formula follow `New.Columns.HeckeEdges.heckeSplit_apply_rep`
in `New/UpperBound/Divisibility/HeckeEdges.lean` of [grh-lean] at `72fead1`.

[grh-lean]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh
-/

public section

open IsDedekindDomain NumberField Representation HeckeRing.GLn
open scoped Pointwise

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n : ℕ} {s : Fin n → ℤˣ} (V : FramedHermitianSpace E s)
  {A W : Type*} [CommSemiring A] [AddCommMonoid W] [Module A W]
  (ρ : Representation A (infiniteAdelicUnitaryGroup E s) W)
  {J : Subgroup (finiteAdelicUnitaryGroup E (Fin n))}
  {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w)

/-- At level `J` containing the local spherical subgroup, evaluate the split Hecke operator
using any finite system of local double coset representatives. Each term is the form at the
original point multiplied on the right by the adelic image of the local representative. -/
theorem splitHeckeOperator_apply_eq_sum {ϖ : w.adicCompletionIntegers E}
    {π : (w.adicCompletion E)ˣ} (hϖ : Irreducible ϖ)
    (hπ : algebraMap _ (w.adicCompletion E) ϖ = π) {j : ℕ}
    (hJ : finiteAdelicUnitaryGroup.sphericalSubgroup E (Fin n) w hw ≤ J)
    {B : Type*} [Fintype B] {b : B → GL (Fin n) (w.adicCompletion E)}
    (hb : (integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) (Fin n)).IsCosetSystem
      (integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) (Fin n))
      (minusculeDiag π n j) b)
    (f : V.algebraicModularFormsOfLevel ρ J 1) (x : finiteAdelicUnitaryGroup E (Fin n)) :
    ((coind V.finiteRationalEmbedding (V.coefficientRep ρ)).splitHeckeOperator w hw j f.val).val x =
      ∑ i, f.val.val (x * finiteAdelicUnitaryGroup.ofSplitPlace E (Fin n) w hw (b i)) := by
  let σ := coind V.finiteRationalEmbedding (V.coefficientRep ρ)
  have hs : f.val ∈ σ.splitSphericalVectors w hw := by
    rw [mem_splitSphericalVectors_iff]
    intro g hg
    apply Subtype.ext
    funext y
    rw [coind_apply_coe_apply]
    simpa only [MonoidHom.one_apply, one_smul] using
      ((V.mem_algebraicModularFormsOfLevel_iff ρ).1 f.property).2 ⟨g, hJ hg⟩ y
  have hs' := (mem_splitSphericalVectors_iff_mem_weightSpace hw).1 hs
  have hsum := (LinearMap.congr_fun (splitHeckeOperator_eq hw σ hϖ hπ j) f.val).trans
    (doubleCosetOperator_apply_eq_sum_of_isCosetSystem hb hs')
  let ev := (LinearMap.proj (R := A) x).comp
    (coindV V.finiteRationalEmbedding (V.coefficientRep ρ)).subtype
  simpa only [ev, σ, map_sum, LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.proj_apply,
    MonoidHom.comp_apply, coind_apply_coe_apply] using congrArg ev hsum

-- Fix the types of both subgroup coercions in the dependent class indices before elaboration.
local notation "Classes" =>
  DoubleCoset.Quotient (V.finiteRationalEmbedding.range : Set (finiteAdelicUnitaryGroup E (Fin n)))
    (J : Set (finiteAdelicUnitaryGroup E (Fin n)))

/-- Evaluate a split Hecke operator in class coordinates. The factorization into a rational
point, the representative of the new class, and a right level element can be chosen simultaneously
for every outgoing edge. The same rational factors compute the operator for all forms. -/
theorem splitHeckeOperator_apply_representatives {ϖ : w.adicCompletionIntegers E}
    {π : (w.adicCompletion E)ˣ} (hϖ : Irreducible ϖ)
    (hπ : algebraMap _ (w.adicCompletion E) ϖ = π) {j : ℕ}
    (hJ : finiteAdelicUnitaryGroup.sphericalSubgroup E (Fin n) w hw ≤ J)
    {B : Type*} [Fintype B] {b : B → GL (Fin n) (w.adicCompletion E)}
    (hb : (integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) (Fin n)).IsCosetSystem
      (integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) (Fin n))
      (minusculeDiag π n j) b)
    (c : Classes → finiteAdelicUnitaryGroup E (Fin n))
    (hc : ∀ q, DoubleCoset.mk V.finiteRationalEmbedding.range J (c q) = q) :
    let point (q : Classes) i := c q * finiteAdelicUnitaryGroup.ofSplitPlace E (Fin n) w hw (b i)
    let origin (q : Classes) i := DoubleCoset.mk V.finiteRationalEmbedding.range J (point q i)
    ∃ (γ : Classes → B → Matrix.unitaryGroupOf V.gram) (η : Classes → B → J),
      (∀ q i, point q i = V.finiteRationalEmbedding (γ q i) * c (origin q i) * η q i) ∧
      ∀ (f : V.algebraicModularFormsOfLevel ρ J 1) q,
        ((coind V.finiteRationalEmbedding (V.coefficientRep ρ)).splitHeckeOperator w hw j
          f.val).val (c q) = ∑ i, V.coefficientRep ρ (γ q i) (f.val.val (c (origin q i))) := by
  classical
  intro point origin
  have hfactor (q : Classes) (i : B) :
      ∃ (γ : Matrix.unitaryGroupOf V.gram) (η : J),
        point q i = V.finiteRationalEmbedding γ * c (origin q i) * η := by
    obtain ⟨_, ⟨γ, rfl⟩, k, hk, he⟩ := DoubleCoset.eq.1 (hc (origin q i))
    exact ⟨γ, ⟨k, hk⟩, he⟩
  choose γ η hγη using hfactor
  refine ⟨γ, η, hγη, fun f q ↦ ?_⟩
  rw [V.splitHeckeOperator_apply_eq_sum ρ hw hϖ hπ hJ hb f]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc
    f.val.val (point q i) = f.val.val (V.finiteRationalEmbedding (γ q i) * c (origin q i)) := by
      rw [hγη]
      simpa only [MonoidHom.one_apply, one_smul] using
        ((V.mem_algebraicModularFormsOfLevel_iff ρ).1 f.property).2 (η q i) _
    _ = V.coefficientRep ρ (γ q i) (f.val.val (c (origin q i))) := f.val.property _ _

end TauCeti.FramedHermitianSpace
