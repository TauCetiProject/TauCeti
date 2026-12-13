/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.CartanMap.HomCoordinate
public import TauCeti.Algebra.Category.GradedModuleCat.Free
public import TauCeti.Algebra.Category.GradedModuleCat.Idempotent.Head
import TauCeti.Algebra.Category.GradedModuleCat.Projective
import TauCeti.Algebra.Category.GradedModuleCat.Reduction
import TauCeti.Algebra.Module.GradedModule.HomogeneousGenerators
import TauCeti.Algebra.Module.GradedModule.Nakayama
import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# Graded projectives over a connected graded algebra

Let `k` be a field and `A` a `k`-algebra with a nonnegative grading `𝒜 : ℤ → Submodule k A`
which is **connected**: its degree-zero piece is the line `k · 1`. The algebra need not be
finite-dimensional; the polynomial ring `k[x]` with `x` in degree one is the motivating example.

Every finitely generated graded `A`-module `P` whose underlying module is projective is graded
free: `P ≅ ⨁ⱼ A{dⱼ}` for finitely many degrees `dⱼ`
(`TauCeti.GradedModuleCat.exists_nonempty_iso_free`). Choose homogeneous elements of `P` whose
classes form a basis of `P / A₊P`; the free graded module on them maps to `P`, and since `A₊`
leaves only the scalars of `𝒜 0 = k · 1`, this map is bijective modulo `A₊`. A graded map
between bounded-below modules with projective target that is bijective modulo `A₊` is an
isomorphism (`TauCeti.GradedModuleCat.isIso_of_bijective_positiveReduction`), and finitely
generated graded modules over a nonnegatively graded algebra are bounded below.

Consequently the class `[A]` of the regular module is a basis of the Laurent Grothendieck group
`K₀^gr(proj A)` over `ℤ[q,q⁻¹]` (`TauCeti.connectedProjectiveBasis`): it spans because
`[⨁ⱼ A{dⱼ}] = (∑ⱼ q^{dⱼ}) [A]`, and it is free because the graded Hom-dimension functional of
the residue field `A / A₊`, `TauCeti.gradedHomShiftCoordinate`, takes the value `1` on it. This is
the projective basis in which the Betti Poincaré series of graded modules over `A` are read off,
for algebras that are not finite-dimensional and to which
`TauCeti.gradedIdempotentProjectiveBasis` does not apply.

## Main results

* `TauCeti.exists_sub_algebraMap_mem_positive`: over a connected grading, every element is a
  scalar modulo the positive part `A₊`.
* `TauCeti.GradedModuleCat.exists_nonempty_iso_free`: a finitely generated graded module with
  projective underlying module is graded free on finitely many shifted generators.
* `TauCeti.laurentK0_projective_of_mem_span_connected`: every class of `K₀^gr(proj A)` is a
  Laurent multiple of `[A]`.
* `TauCeti.connectedProjectiveBasis` and `TauCeti.connectedProjectiveBasis_apply`: the basis `[A]`
  of `K₀^gr(proj A)` over `ℤ[q,q⁻¹]`.

## References

* C. Năstăsescu and F. Van Oystaeyen, *Methods of Graded Rings*, Section 2.3, for graded
  Nakayama arguments and graded free modules.
-/

public section

noncomputable section

namespace TauCeti

open CategoryTheory LaurentPolynomial
open _root_.DirectSum

universe uk uA

variable {k : Type uk} [Field k] {A : Type uA} [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜]
  (hneg : ∀ p < 0, 𝒜 p = ⊥) (h₀ : 𝒜 0 ≤ k ∙ (1 : A))

include hneg h₀

/-- **Over a connected grading every element is a scalar modulo `A₊`**: if `A` is nonnegatively
graded with degree-zero piece `k · 1`, then `a - c · 1` lies in the positive part `A₊` for the
scalar `c` of the degree-zero component of `a`. -/
theorem exists_sub_algebraMap_mem_positive (a : A) :
    ∃ c : k, a - algebraMap k A c ∈ ⨆ (i : ℤ) (_ : 0 < i), 𝒜 i := by
  classical
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (h₀ (decompose 𝒜 a 0).property)
  refine ⟨c, ?_⟩
  set x := a - algebraMap k A c
  -- `x` has no component in degree zero, and none in negative degrees.
  have hx0 : (decompose 𝒜 x 0 : A) = 0 := by
    have hc1 : algebraMap k A c ∈ 𝒜 0 := by
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ c (SetLike.one_mem_graded 𝒜)
    rw [decompose_sub, DirectSum.sub_apply, Submodule.coe_sub, decompose_of_mem_same 𝒜 hc1,
      Algebra.algebraMap_eq_smul_one, hc, sub_self]
  rw [← DirectSum.sum_support_decompose 𝒜 x]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hi' : 0 < i := by
    by_contra h
    rcases (not_lt.1 h).lt_or_eq with h | rfl
    · refine DFinsupp.mem_support_iff.1 hi (Subtype.ext ?_)
      have := (decompose 𝒜 x i).property
      simp only [hneg i h, Submodule.mem_bot] at this
      simpa using this
    · exact DFinsupp.mem_support_iff.1 hi (Subtype.ext hx0)
  exact Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi' (decompose 𝒜 x i).property)

/-- Over a connected grading, the classes of a family generating a graded module `M` over `A`
span `M / A₊M` over `k`. -/
private theorem span_range_mk_eq_top {M : GradedModuleCat.{uA} 𝒜} {ι : Type*} (g : ι → M)
    (hg : Submodule.span A (Set.range g) = ⊤) :
    Submodule.span k (Set.range fun i => (Submodule.Quotient.mk (g i) :
      M ⧸ (⨆ (i : ℤ) (_ : 0 < i), 𝒜 i) • (⊤ : Submodule k M))) = ⊤ := by
  rw [eq_top_iff]
  rintro z -
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ z
  have hy : y ∈ Submodule.span A (Set.range g) := hg ▸ Submodule.mem_top
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact Submodule.subset_span ⟨i, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => simpa only [map_add] using Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    obtain ⟨c, hc⟩ := exists_sub_algebraMap_mem_positive hneg h₀ a
    -- modulo `A₊M`, the scalar `a` acts as `c`
    have hax : Submodule.mkQ _ (a • x) = c • Submodule.mkQ
        ((⨆ (i : ℤ) (_ : 0 < i), 𝒜 i) • (⊤ : Submodule k M)) x := by
      rw [← map_smul, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
        ← algebraMap_smul A c x, ← sub_smul]
      exact Submodule.smul_mem_smul hc Submodule.mem_top
    rw [hax]
    exact Submodule.smul_mem _ c hx

/-- Over a connected grading, the classes of the generators of a graded free module span its
reduction modulo `A₊`. -/
private theorem span_range_mk_freeGenerator_eq_top {I : Type uA} (d : I → ℤ) :
    Submodule.span k (Set.range fun j => (Submodule.Quotient.mk
      (GradedModuleCat.freeGenerator (𝒜 := 𝒜) (d := d) j) :
        GradedModuleCat.free 𝒜 d ⧸ (⨆ (i : ℤ) (_ : 0 < i), 𝒜 i) •
          (⊤ : Submodule k (GradedModuleCat.free 𝒜 d)))) = ⊤ := by
  refine span_range_mk_eq_top hneg h₀ _ ?_
  let y : ∀ j, (GradedModuleCat.free 𝒜 d).grading.piece (d j) :=
    fun j => ⟨_, GradedModuleCat.freeGenerator_mem_free_piece j⟩
  -- the extension of the generators is the identity, which is surjective
  have hid : GradedModuleCat.freeLift y = 𝟙 _ :=
    GradedModuleCat.free_hom_ext fun j => GradedModuleCat.freeLift_generator y j
  refine (GradedModuleCat.freeLift_surjective_iff y).1 ?_
  rw [hid]
  exact Function.surjective_id

/-- **Finitely generated graded projectives over a connected graded algebra are graded free.**
If `A` is nonnegatively graded with degree-zero piece `k · 1`, a finitely generated graded module
`P` whose underlying module is projective is isomorphic to a graded free module `⨁ⱼ A{dⱼ}` on
finitely many generators. The generators are homogeneous lifts of a basis of `P / A₊P`. -/
theorem GradedModuleCat.exists_nonempty_iso_free (P : GradedModuleCat.{uA} 𝒜)
    [Module.Finite A P] [Module.Projective A P] :
    ∃ (I : Type uA) (_ : Fintype I) (d : I → ℤ), Nonempty (P ≅ GradedModuleCat.free 𝒜 d) := by
  classical
  obtain ⟨G, hG, hspan⟩ := GradedModule.exists_finset_homogeneous_span (B := A) P.grading.piece
  let v : G → P ⧸ (⨆ (i : ℤ) (_ : 0 < i), 𝒜 i) • (⊤ : Submodule k P) :=
    fun g => Submodule.Quotient.mk g.val.2
  have hv : Submodule.span k (Set.range v) = ⊤ :=
    span_range_mk_eq_top hneg h₀ (fun g : G => g.val.2) hspan
  obtain ⟨κ, a, ha, hspan', hli⟩ := exists_linearIndependent' k v
  have : Finite κ := Finite.of_injective a ha
  let : Fintype κ := Fintype.ofFinite κ
  let d : κ → ℤ := fun j => (a j).val.1
  let x : ∀ j, P.grading.piece (d j) := fun j => ⟨(a j).val.2, hG _ (a j).property⟩
  let f : GradedModuleCat.free 𝒜 d ⟶ P := GradedModuleCat.freeLift x
  -- the reduction of `f` sends the class of the `j`th generator to `v (a j)`
  have hgen (j : κ) : GradedModuleCat.positiveReduction f
      (Submodule.Quotient.mk (GradedModuleCat.freeGenerator (𝒜 := 𝒜) (d := d) j)) = v (a j) := by
    rw [GradedModuleCat.positiveReduction_mk]
    exact congrArg Submodule.Quotient.mk (GradedModuleCat.freeLift_generator x j)
  have hbij : Function.Bijective (GradedModuleCat.positiveReduction f) := by
    constructor
    · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro z hz
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).1
        (span_range_mk_freeGenerator_eq_top hneg h₀ d ▸ Submodule.mem_top (x := z))
      rw [LinearMap.mem_ker, map_sum] at hz
      simp only [map_smul, hgen] at hz
      have hc := Fintype.linearIndependent_iff.1 hli c hz
      simp [hc]
    · rw [← LinearMap.range_eq_top, eq_top_iff, ← hv, ← hspan', Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact ⟨_, hgen j⟩
  have : Module.Finite A (GradedModuleCat.free 𝒜 d) :=
    inferInstanceAs (Module.Finite A (⨁ _ : κ, A))
  -- finitely generated graded modules over a nonnegative grading are bounded below
  have := P.gradedSMul
  have := (GradedModuleCat.free 𝒜 d).gradedSMul
  obtain ⟨bF, hbF⟩ := InternalGrading.exists_piece_eq_bot_of_lt_of_moduleFinite 𝒜 hneg
    (G := (GradedModuleCat.free 𝒜 d).grading)
  obtain ⟨bP, hbP⟩ := InternalGrading.exists_piece_eq_bot_of_lt_of_moduleFinite 𝒜 hneg
    (G := P.grading)
  have : IsIso f := GradedModuleCat.isIso_of_bijective_positiveReduction hbF hbP f hbij
  exact ⟨κ, inferInstance, d, ⟨(asIso f).symm⟩⟩

/-! ### The basis `[A]` of `K₀^gr(proj A)` -/

omit hneg h₀ in
/-- **The regular graded module is the graded ideal `A · 1`**, the idempotent projective
`TauCeti.gradedIdempotentProjective` of the idempotent `1`. -/
def GradedModuleCat.regularIsoGradedIdempotentProjectiveOne :
    GradedModuleCat.regular (𝒜 := 𝒜) ≅
      (gradedIdempotentProjective IsIdempotentElem.one (SetLike.one_mem_graded 𝒜)).obj :=
  GradedModuleCat.isoMk (LinearEquiv.ofTop _ Ideal.span_singleton_one).symm fun p x => by
    rw [GradedModuleCat.mem_ofIdeal_piece_iff
        (Ideal.isHomogeneous_span_singleton 𝒜 ⟨0, SetLike.one_mem_graded 𝒜⟩),
      GradedModuleCat.regular_grading_piece, LinearEquiv.coe_ofTop_symm_apply]

omit hneg h₀ in
/-- The regular module and the idempotent projective `A · 1` have the same class. -/
private theorem laurentK0_of_regular :
    LaurentK0.of.{uA} (gradedFiniteProjectiveModulesExactStructure 𝒜)
        ⟨GradedModuleCat.regular (𝒜 := 𝒜), gradedFiniteProjectiveModules_iff.2
          ⟨inferInstanceAs (Module.Finite A A), inferInstanceAs (Module.Projective A A)⟩⟩ =
      LaurentK0.of.{uA} _ (gradedIdempotentProjective IsIdempotentElem.one
        (SetLike.one_mem_graded 𝒜)) :=
  LaurentK0.of_congr.{uA} _
    (ObjectProperty.isoMk _ GradedModuleCat.regularIsoGradedIdempotentProjectiveOne)

/-- **The class `[A]` spans `K₀^gr(proj A)`** over `ℤ[q,q⁻¹]`, for a connected graded algebra:
every finite graded projective is graded free, and `[⨁ⱼ A{dⱼ}] = (∑ⱼ q^{dⱼ}) [A]`. -/
theorem span_singleton_of_gradedIdempotentProjective_one_eq_top :
    Submodule.span (LaurentPolynomial ℤ)
        {LaurentK0.of.{uA} (gradedFiniteProjectiveModulesExactStructure 𝒜)
          (gradedIdempotentProjective IsIdempotentElem.one (SetLike.one_mem_graded 𝒜))} = ⊤ := by
  set G := Submodule.span (LaurentPolynomial ℤ)
    {LaurentK0.of.{uA} (gradedFiniteProjectiveModulesExactStructure 𝒜)
      (gradedIdempotentProjective IsIdempotentElem.one (SetLike.one_mem_graded 𝒜))}
  have hR : gradedFiniteProjectiveModules 𝒜 (GradedModuleCat.regular (𝒜 := 𝒜)) :=
    gradedFiniteProjectiveModules_iff.2
      ⟨inferInstanceAs (Module.Finite A A), inferInstanceAs (Module.Projective A A)⟩
  -- the class of every object lies in the span of `[A]`
  have hobj (M : (gradedFiniteProjectiveModules 𝒜).FullSubcategory) :
      LaurentK0.of.{uA} (gradedFiniteProjectiveModulesExactStructure 𝒜) M ∈ G := by
    obtain ⟨hfin, hproj⟩ := gradedFiniteProjectiveModules_iff.1 M.property
    obtain ⟨I, _, d, ⟨e⟩⟩ := M.obj.exists_nonempty_iso_free hneg h₀
    have hfree := gradedFiniteProjectiveModules_directSumObj.{uA, uk, uA}
      (fun j => (GradedModuleCat.regular (𝒜 := 𝒜)).shiftObj (d j))
      (fun j => gradedFiniteProjectiveModules_shiftObj hR (d j))
    rw [LaurentK0.of_congr.{uA} _ (ObjectProperty.isoMk _ e :
        M ≅ ⟨GradedModuleCat.free 𝒜 d, hfree⟩),
      laurentK0_projective_of_directSumObj.{uA, uk, uA} _
        fun j => gradedFiniteProjectiveModules_shiftObj hR (d j)]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [laurentK0_projective_of_shiftObj ⟨_, hR⟩ (d j), laurentK0_of_regular]
    exact G.smul_mem _ (Submodule.subset_span rfl)
  refine top_unique fun x _ => ?_
  clear ‹x ∈ ⊤›
  obtain ⟨x, rfl⟩ :=
    (LaurentK0.ofExactK0.{uA} (gradedFiniteProjectiveModulesExactStructure 𝒜)).surjective x
  induction x using ExactK0.induction_on with
  | zero => simp
  | of M => simpa using hobj M
  | add x y hx hy => simpa using G.add_mem hx hy
  | neg x hx => simpa using G.neg_mem hx

omit h₀ in
/-- The residue field `A / A₊` of a connected graded algebra is one-dimensional. -/
private theorem finrank_gradedPositiveMulQuotient_one [Nontrivial A]
    (hspan : 𝒜 0 ≤ Submodule.span k (Set.range fun _ : Unit => (1 : A))) :
    Module.finrank k (gradedPositiveMulQuotient 𝒜 (SetLike.one_mem_graded 𝒜)) = 1 :=
  finrank_gradedIdempotentHead (I := Unit) (e := fun _ => (1 : A)) hneg
    (CompleteOrthogonalIdempotents.unique_iff.2 rfl).toOrthogonalIdempotents
    (fun _ => SetLike.one_mem_graded 𝒜) hspan () one_ne_zero

omit h₀ in
/-- The graded Hom-dimension functional of the residue field `A / A₊` takes the value `1` on the
class `[A]`. -/
private theorem gradedHomShiftCoordinate_of_gradedIdempotentProjective_one [Nontrivial A]
    (hspan : 𝒜 0 ≤ Submodule.span k (Set.range fun _ : Unit => (1 : A)))
    [Module.Finite k (gradedPositiveMulQuotient 𝒜 (SetLike.one_mem_graded 𝒜))] :
    gradedHomShiftCoordinate (gradedPositiveMulQuotient 𝒜 (SetLike.one_mem_graded 𝒜))
        (LaurentK0.of.{uA} (gradedFiniteProjectiveModulesExactStructure 𝒜)
          (gradedIdempotentProjective IsIdempotentElem.one (SetLike.one_mem_graded 𝒜))) = 1 := by
  rw [gradedHomShiftCoordinate_gradedIdempotentProjective]
  convert map_one (invert (R := ℤ))
  ext p
  rw [GradedModuleCat.coeff_smulGradedDimension, one_smul, coeff_one]
  split_ifs with hp
  · subst hp
    rw [gradedPositiveMulQuotient_piece_zero_eq_top hneg IsIdempotentElem.one, finrank_top,
      finrank_gradedPositiveMulQuotient_one hneg hspan, Nat.cast_one]
  · rw [gradedPositiveMulQuotient_piece_eq_bot hneg IsIdempotentElem.one _ hp, finrank_bot,
      Nat.cast_zero]

/-- **The basis `[A]` of `K₀^gr(proj A)`** over `ℤ[q,q⁻¹]`, for a nontrivial nonnegatively graded
algebra over a field whose degree-zero piece is `k · 1`. The algebra need not be
finite-dimensional. Its unique vector is the class of the regular module, as the graded ideal
`A · 1` (`TauCeti.connectedProjectiveBasis_apply`). -/
def connectedProjectiveBasis [Nontrivial A] :
    Module.Basis Unit (LaurentPolynomial ℤ)
      (LaurentK0.{uA} (gradedFiniteProjectiveModulesExactStructure 𝒜)) := by
  have hspan : 𝒜 0 ≤ Submodule.span k (Set.range fun _ : Unit => (1 : A)) := by
    rwa [Set.range_const]
  have := Module.finite_of_finrank_eq_succ (finrank_gradedPositiveMulQuotient_one hneg hspan)
  refine Module.Basis.mk (v := fun _ : Unit => LaurentK0.of.{uA} _
    (gradedIdempotentProjective IsIdempotentElem.one (SetLike.one_mem_graded 𝒜))) ?_ ?_
  · refine LinearIndependent.of_comp
      (gradedHomShiftCoordinate (gradedPositiveMulQuotient 𝒜 (SetLike.one_mem_graded 𝒜))) ?_
    convert (Module.Basis.singleton Unit (LaurentPolynomial ℤ)).linearIndependent using 1
    funext i
    rw [Function.comp_apply, Module.Basis.singleton_apply]
    exact gradedHomShiftCoordinate_of_gradedIdempotentProjective_one hneg hspan
  · rw [Set.range_const, span_singleton_of_gradedIdempotentProjective_one_eq_top hneg h₀]

/-- The vector of `TauCeti.connectedProjectiveBasis` is the class `[A]` of the regular module, as
the graded ideal generated by `1`. -/
@[simp]
theorem connectedProjectiveBasis_apply [Nontrivial A] (i : Unit) :
    connectedProjectiveBasis hneg h₀ i =
      LaurentK0.of.{uA} (gradedFiniteProjectiveModulesExactStructure 𝒜)
        (gradedIdempotentProjective IsIdempotentElem.one (SetLike.one_mem_graded 𝒜)) := by
  rw [connectedProjectiveBasis]
  exact Module.Basis.mk_apply _ _ i

end TauCeti
