/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Homology.Linear
public import Mathlib.Algebra.Homology.LinearYonedaObj
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Preadditive.Comma
public import TauCeti.Algebra.Homology.LinearHomComplex.ChainDual
public import TauCeti.Algebra.Module.Involution.FormDual
import TauCeti.Algebra.Homology.Single.Basic
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# The dual complex with coefficients in a module with involution

Let `J` be a module with involution on `M` over a ring `R`, and write `D P = Hom_R(P, M)` for the
coefficient dual of a left module (`TauCeti.ModuleWithInvolution.FormDual`), a left module through
the second action. The **dual complex** `DC` of a chain complex `C` of left `R`-modules indexed by
`ℤ` has `(DC)_p = D(C_(-p))`, and differential `d f = (-1)^(p + 1) f ∘ d_C` on a functional `f` of
degree `p`. Up to the sign convention for its differential, this is Ranicki's dual complex
`C^(-*)` with coefficients in `M`: the source of the map `DC → C` underlying an `n`-dimensional
symmetric structure.

The sign convention is that of the ordinary dual `ChainComplex.linearDual` over a commutative
ring, which is the case of the coefficient `R` with the identity involution
(`TauCeti.ModuleWithInvolution.formDualComplexTrivialIso`).

**The bidual map.** The signed evaluation `x ↦ (-1)^|x| (f ↦ J (f x))` is a morphism of complexes
`C ⟶ DDC` (`TauCeti.ModuleWithInvolution.formDualComplexEval`). It is natural and satisfies the
triangle identity with the dual of a map, and it is an isomorphism exactly when coefficient
evaluation `P → DDP` is bijective on every term. This holds for complexes of finitely generated
projective modules as soon as the second action identifies `R` with `End_R(M)`, as it does for an
invertible coefficient. The signed evaluation and its proofs follow the bidual map
`ChainComplex.bidualHom` of the ordinary dual, in
`TauCeti/Algebra/Homology/LinearHomComplex/ChainDual.lean`.

The dual of a complex of finitely generated projective modules is again one when `M` is finitely
generated projective, by the instances `TauCeti.ModuleWithInvolution.FormDual.finite` and
`TauCeti.ModuleWithInvolution.FormDual.projective` on its terms.

**Homotopy invariance.** Dualizing takes chain homotopies to chain homotopies, so the dual of a
homotopy equivalence is a homotopy equivalence
(`HomotopyEquiv.formDualComplex`). Ranicki's constructions are therefore independent of the
chosen projective model of a complex.

## Main definitions

* `TauCeti.ModuleWithInvolution.formDualComplex`: the dual complex `DC`.
* `TauCeti.ModuleWithInvolution.formDualComplexMap`: the dual `DL ⟶ DK` of a morphism `K ⟶ L`.
* `TauCeti.ModuleWithInvolution.formDualComplexFunctor`: dualizing as a contravariant additive
  functor.
* `TauCeti.ModuleWithInvolution.formDualArrowFunctor`: dualizing morphisms of complexes, as a
  contravariant additive functor.
* `TauCeti.ModuleWithInvolution.formDualComplexSplitting`: the dual of a degreewise split sequence.
* `TauCeti.ModuleWithInvolution.formDualComplexEval`: the bidual map `C ⟶ DDC`.
* `Homotopy.formDualComplexMap`: the dual of a chain homotopy.
* `HomotopyEquiv.formDualComplex`: the dual of a homotopy equivalence.
* `TauCeti.ModuleWithInvolution.formDualComplexSingleIso`: the dual of a module in degree `0` is its
  coefficient dual in degree `0`.
* `TauCeti.ModuleWithInvolution.formDualComplexTrivialIso`: for the identity involution on `R`
  over a commutative ring, the dual complex is the ordinary dual `ChainComplex.linearDual`.

## Main results

* `TauCeti.ModuleWithInvolution.isBilimitFormDualComplexBicone`: the dual of a biproduct is the
  biproduct of the duals, with injections and projections exchanged.
* `TauCeti.ModuleWithInvolution.exactAt_formDualComplex_iff`: `DC` is exact in degree `p` if and
  only if the complex `Hom(C, M)` is exact in degree `-p`.
* `TauCeti.ModuleWithInvolution.formDualComplexEval_naturality` and
  `TauCeti.ModuleWithInvolution.formDualComplexEval_comp_formDualComplexMap_formDualComplexEval`:
  naturality and the triangle identity of the bidual map.
* `TauCeti.ModuleWithInvolution.isIso_formDualComplexEval_iff`: the bidual map is an isomorphism
  exactly when coefficient evaluation is bijective on every term.
* `TauCeti.ModuleWithInvolution.isIso_formDualComplexEval`: it is an isomorphism for complexes of
  finitely generated projective modules when the second action is bijective.

## References

* A. Ranicki, *The algebraic theory of surgery I. Foundations*, Proc. London Math. Soc. (3) 40
  (1980), 87–192, §1, pp. 96–104 (the dual complex `C^(-*)` and the duality isomorphism).
* B. Calmès, E. Dotto, Y. Harpaz, F. Hebestreit, M. Land, K. Moi, D. Nardin, T. Nikolaus and
  W. Steimle, *Hermitian K-theory for stable ∞-categories III: Grothendieck–Witt groups of
  rings*, arXiv:2009.07225v4, Definition 1.2.19.
-/

public section

noncomputable section

open CategoryTheory Limits HomologicalComplex ComplexShape

universe u v

namespace TauCeti.ModuleWithInvolution

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
  (J : ModuleWithInvolution R M)

/-- The **dual complex** `DC` of a chain complex `C` of left `R`-modules, with coefficients in the
module with involution `J`: in degree `p` the coefficient dual `Hom_R(C_(-p), M)`, with
differential `d f = (-1)^(p + 1) f ∘ d_C` on a functional `f` of degree `p`. It is an abbreviation
whose terms are the coefficient duals themselves, so that its elements are `M`-valued
functionals. -/
abbrev formDualComplex (C : ChainComplex (ModuleCat.{v} R) ℤ) : ChainComplex (ModuleCat.{v} R) ℤ
    where
  X p := ModuleCat.of R (J.FormDual (C.X (-p)))
  d p q := (p + 1).negOnePow • ModuleCat.ofHom (J.formDualMap (C.d (-q) (-p)).hom)
  shape p q h := by
    rw [C.shape (-q) (-p) (by simp only [down_Rel] at h ⊢; omega)]
    simp
  d_comp_d' p q r _ _ := by
    rw [Linear.units_smul_comp, Linear.comp_units_smul, ← ModuleCat.ofHom_comp,
      ← formDualMap_comp, ← ModuleCat.hom_comp, C.d_comp_d]
    simp

variable {J} {K L N : ChainComplex (ModuleCat.{v} R) ℤ}

/-- The differential of the dual complex is `(-1)^(p + 1)` times the dual of `d_C`. -/
theorem formDualComplex_d (p q : ℤ) :
    (J.formDualComplex K).d p q =
      (p + 1).negOnePow • ModuleCat.ofHom (J.formDualMap (K.d (-q) (-p)).hom) :=
  (rfl)

/-- **The differential of the dual complex.** On a functional `f` of degree `p`, the differential
is `d f = (-1)^(p + 1) f ∘ d_C`. -/
theorem formDualComplex_d_apply (p q : ℤ) (f : (J.formDualComplex K).X p) (x : K.X (-q)) :
    ((J.formDualComplex K).d p q).hom f x = (p + 1).negOnePow • f ((K.d (-q) (-p)).hom x) := by
  rw [formDualComplex_d]
  simp [Units.smul_def]

variable (K) in
/-- Moving a functional of `DC` from degree `p` to degree `q = p` reads it on `C_(-q)` through
`C_(-q) = C_(-p)`. -/
theorem formDualComplex_XIsoOfEq_hom_apply {p q : ℤ} (h : p = q)
    (f : (J.formDualComplex K).X p) (x : K.X (-q)) :
    ((J.formDualComplex K).XIsoOfEq h).hom.hom f x =
      f ((K.XIsoOfEq (congrArg Neg.neg h).symm).hom.hom x) := by
  subst h
  simp

variable (K) in
/-- The dual complex vanishes in degree `p` when `C` vanishes in degree `-p`. In particular the
dual of a complex concentrated in degrees `[0, n]` is concentrated in degrees `[-n, 0]`. -/
theorem isZero_formDualComplex_X {p : ℤ} (h : IsZero (K.X (-p))) :
    IsZero ((J.formDualComplex K).X p) := by
  rw [ModuleCat.isZero_iff_subsingleton] at h ⊢
  refine ⟨fun f g ↦ FormDual.ext (J := J) fun x ↦ ?_⟩
  rw [Subsingleton.elim x 0, map_zero, map_zero]

variable (J K) in
/-- The dual complex `DK` is exact in degree `p` if and only if `Hom(K, M)` is exact in degree `-p`.
The two complexes have the same terms up to regrading, and differentials equal up to sign. -/
theorem exactAt_formDualComplex_iff (p : ℤ) :
    (J.formDualComplex K).ExactAt p ↔
      (K.linearYonedaObj ℤ (ModuleCat.of R M)).ExactAt (-p) := by
  rw [exactAt_iff' _ (p + 1) p (p - 1) ((down ℤ).prev_eq' rfl) ((down ℤ).next_eq' (by simp)),
    exactAt_iff' _ (-(p + 1)) (-p) (-(p - 1)) ((up ℤ).prev_eq' (by simp))
      ((up ℤ).next_eq' (by simp; ring)),
    ShortComplex.ShortExact.moduleCat_exact_iff_function_exact,
    ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  -- In degree `q`, a morphism `K_(-q) ⟶ M` is sent to its linear map, a coefficient functional.
  let e (q : ℤ) : (K.X (-q) ⟶ ModuleCat.of R M) ≃+ J.FormDual (K.X (-q)) :=
    ModuleCat.homAddEquiv.trans (FormDual.ofLinearMap J)
  have he (q : ℤ) (f : K.X (-q) ⟶ ModuleCat.of R M) (x : K.X (-q)) : e q f x = f.hom x := by
    rw [AddEquiv.trans_apply, FormDual.ofLinearMap_apply, ModuleCat.homAddEquiv_apply]
  -- The outer terms absorb the signs of the two differentials.
  refine Function.Exact.iff_of_ladder_addEquiv
    (f₁₂ := ((K.linearYonedaObj ℤ (ModuleCat.of R M)).d (-(p + 1)) (-p)).hom.toAddMonoidHom)
    (f₂₃ := ((K.linearYonedaObj ℤ (ModuleCat.of R M)).d (-p) (-(p - 1))).hom.toAddMonoidHom)
    (g₁₂ := ((J.formDualComplex K).d (p + 1) p).hom.toAddMonoidHom)
    (g₂₃ := ((J.formDualComplex K).d p (p - 1)).hom.toAddMonoidHom)
    ((e (p + 1)).trans (DistribMulAction.toAddEquiv _ (p + 1 + 1).negOnePow)) (e p)
    ((e (p - 1)).trans (DistribMulAction.toAddEquiv _ (p + 1).negOnePow))
    (AddMonoidHom.ext fun f ↦ FormDual.ext (J := J) fun x ↦ ?_)
    (AddMonoidHom.ext fun f ↦ FormDual.ext (J := J) fun x ↦ ?_)
  · simp [he, Units.smul_def, smul_smul]
  · simp [he, Units.smul_def]

variable (J) in
/-- The dual `DL ⟶ DK` of a morphism of chain complexes `φ : K ⟶ L`, precomposing functionals
with `φ`. -/
def formDualComplexMap (φ : K ⟶ L) : J.formDualComplex L ⟶ J.formDualComplex K where
  f p := ModuleCat.ofHom (J.formDualMap (φ.f (-p)).hom)
  comm' p q _ := by
    simp only [Linear.comp_units_smul, Linear.units_smul_comp,
      ← ModuleCat.ofHom_comp, ← formDualMap_comp, ← ModuleCat.hom_comp, φ.comm]

/-- The component of the dual of `φ` in degree `p` is the dual of `φ` in degree `-p`. -/
theorem formDualComplexMap_f (φ : K ⟶ L) (p : ℤ) :
    (J.formDualComplexMap φ).f p = ModuleCat.ofHom (J.formDualMap (φ.f (-p)).hom) :=
  (rfl)

/-- The dual of `φ` sends a functional `f` on `L_(-p)` to `f ∘ φ`. -/
@[simp]
theorem formDualComplexMap_f_apply (φ : K ⟶ L) (p : ℤ) (f : (J.formDualComplex L).X p)
    (x : K.X (-p)) :
    ((J.formDualComplexMap φ).f p).hom f x = f ((φ.f (-p)).hom x) := by
  rw [formDualComplexMap_f, ModuleCat.hom_ofHom, formDualMap_apply]

variable (J K) in
/-- The dual of the identity is the identity. -/
@[simp]
theorem formDualComplexMap_id : J.formDualComplexMap (𝟙 K) = 𝟙 _ := by
  ext p : 1
  simp [formDualComplexMap_f]

/-- The dual of a composite is the composite of the duals, in the opposite order. -/
@[simp, reassoc]
theorem formDualComplexMap_comp (φ : K ⟶ L) (ψ : L ⟶ N) :
    J.formDualComplexMap (φ ≫ ψ) = J.formDualComplexMap ψ ≫ J.formDualComplexMap φ := by
  ext p : 1
  simp [formDualComplexMap_f]

variable (J K L) in
/-- The dual of the zero morphism is zero. -/
@[simp]
theorem formDualComplexMap_zero : J.formDualComplexMap (0 : K ⟶ L) = 0 := by
  ext p : 1
  simp [formDualComplexMap_f]

/-- Dualizing is additive. -/
@[simp]
theorem formDualComplexMap_add (φ ψ : K ⟶ L) :
    J.formDualComplexMap (φ + ψ) = J.formDualComplexMap φ + J.formDualComplexMap ψ := by
  ext p : 1
  simp [formDualComplexMap_f]

/-- Dualizing commutes with negation. -/
@[simp]
theorem formDualComplexMap_neg (φ : K ⟶ L) :
    J.formDualComplexMap (-φ) = -J.formDualComplexMap φ := by
  rw [eq_neg_iff_add_eq_zero, ← formDualComplexMap_add, neg_add_cancel, formDualComplexMap_zero]

/-- Dualizing commutes with subtraction. -/
@[simp]
theorem formDualComplexMap_sub (φ ψ : K ⟶ L) :
    J.formDualComplexMap (φ - ψ) = J.formDualComplexMap φ - J.formDualComplexMap ψ := by
  rw [sub_eq_add_neg, formDualComplexMap_add, formDualComplexMap_neg, sub_eq_add_neg]

variable (J) in
/-- Dualizing, as a contravariant **functor** on chain complexes. -/
-- Exposed and implicitly reducible, so that the types of the images of morphisms under the functor
-- are recognised as types of morphisms between dual complexes.
@[expose, simps obj map, implicit_reducible]
def formDualComplexFunctor :
    (ChainComplex (ModuleCat.{v} R) ℤ)ᵒᵖ ⥤ ChainComplex (ModuleCat.{v} R) ℤ where
  obj K := J.formDualComplex K.unop
  map φ := J.formDualComplexMap φ.unop

instance : J.formDualComplexFunctor.Additive where

variable (J) in
/-- Dualizing, as a contravariant **functor on morphisms** of chain complexes: it sends
`f : K ⟶ L` to `Df : DL ⟶ DK`, and a commutative square to the square of the duals of its sides. -/
-- Exposed and implicitly reducible for the same reason as `formDualComplexFunctor`.
@[expose, implicit_reducible]
def formDualArrowFunctor :
    (Arrow (ChainComplex (ModuleCat.{v} R) ℤ))ᵒᵖ ⥤ Arrow (ChainComplex (ModuleCat.{v} R) ℤ) :=
  (Comma.opFunctor (𝟭 _) (𝟭 _)).leftOp ⋙ J.formDualComplexFunctor.mapArrow

/-- The dual of a morphism `f` of complexes, as an arrow, is `Df`. -/
@[simp]
theorem formDualArrowFunctor_obj (f : (Arrow (ChainComplex (ModuleCat.{v} R) ℤ))ᵒᵖ) :
    J.formDualArrowFunctor.obj f = Arrow.mk (J.formDualComplexMap f.unop.hom) :=
  rfl

/-- The dual of a commutative square is the square of the duals of its sides. -/
@[simp]
theorem formDualArrowFunctor_map {f g : (Arrow (ChainComplex (ModuleCat.{v} R) ℤ))ᵒᵖ} (α : f ⟶ g) :
    J.formDualArrowFunctor.map α =
      Arrow.homMk (f := Arrow.mk (J.formDualComplexMap f.unop.hom))
        (g := Arrow.mk (J.formDualComplexMap g.unop.hom))
        (J.formDualComplexMap α.unop.right) (J.formDualComplexMap α.unop.left)
        (by simp only [Arrow.mk_hom, ← formDualComplexMap_comp, Arrow.w]) :=
  rfl

instance : J.formDualArrowFunctor.Additive where
  map_add {_ _ α β} := by
    ext : 1 <;> simp

/-- The dual of a zero complex is zero. -/
theorem isZero_formDualComplex (hK : IsZero K) : IsZero (J.formDualComplex K) := by
  simpa using J.formDualComplexFunctor.map_isZero hK.op

variable (J) in
/-- **The dual of a degreewise split sequence** `X₁ ⟶ X₂ ⟶ X₃` of chain complexes is the degreewise
split sequence `DX₃ ⟶ DX₂ ⟶ DX₁`: in degree `i` its retraction is the dual of the section, and its
section the dual of the retraction, of the given splitting in degree `-i`. -/
def formDualComplexSplitting {S : ShortComplex (ChainComplex (ModuleCat.{v} R) ℤ)}
    (σ : ∀ i, (S.map (eval _ _ i)).Splitting) (i : ℤ) :
    ((S.op.map J.formDualComplexFunctor).map (eval _ _ i)).Splitting where
  r := ModuleCat.ofHom (J.formDualMap (σ (-i)).s.hom)
  s := ModuleCat.ofHom (J.formDualMap (σ (-i)).r.hom)
  f_r := by
    have h : (σ (-i)).s ≫ S.g.f (-i) = 𝟙 _ := (σ (-i)).s_g
    change (J.formDualComplexMap S.g).f i ≫ _ = 𝟙 _
    rw [formDualComplexMap_f, ← ModuleCat.ofHom_comp, ← formDualMap_comp, ← ModuleCat.hom_comp, h]
    simp
  s_g := by
    have h : S.f.f (-i) ≫ (σ (-i)).r = 𝟙 _ := (σ (-i)).f_r
    change _ ≫ (J.formDualComplexMap S.f).f i = 𝟙 _
    rw [formDualComplexMap_f, ← ModuleCat.ofHom_comp, ← formDualMap_comp, ← ModuleCat.hom_comp, h]
    simp
  id := by
    have h : ((σ (-i)).r ≫ S.f.f (-i) : S.X₂.X (-i) ⟶ S.X₂.X (-i)) +
      (S.g.f (-i) ≫ (σ (-i)).s : S.X₂.X (-i) ⟶ S.X₂.X (-i)) = 𝟙 _ := (σ (-i)).id
    change (ModuleCat.ofHom _ ≫ (J.formDualComplexMap S.g).f i :
        (J.formDualComplex S.X₂).X i ⟶ (J.formDualComplex S.X₂).X i) +
      ((J.formDualComplexMap S.f).f i ≫ ModuleCat.ofHom _ :
        (J.formDualComplex S.X₂).X i ⟶ (J.formDualComplex S.X₂).X i) = 𝟙 _
    rw [formDualComplexMap_f, formDualComplexMap_f, ← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_comp,
      ← formDualMap_comp, ← formDualMap_comp, ← ModuleCat.ofHom_add, ← formDualMap_add, add_comm,
      ← ModuleCat.hom_comp, ← ModuleCat.hom_comp, ← ModuleCat.hom_add, h]
    simp

variable (J) in
/-- The **dual of a binary bicone** `K ⇄ P ⇄ L` of chain complexes is the binary bicone
`DK ⇄ DP ⇄ DL`, the image of the opposite bicone under `formDualComplexFunctor`. Dualizing
exchanges the injections and the projections. -/
-- Exposed and implicitly reducible, because the types of the projection lemmas depend on `pt`.
@[expose, simps! pt fst snd inl inr, implicit_reducible]
def formDualComplexBicone (b : BinaryBicone K L) :
    BinaryBicone (J.formDualComplex K) (J.formDualComplex L) where
  __ := J.formDualComplexFunctor.mapBinaryBicone b.op
  pt := J.formDualComplex b.pt

variable (J) in
/-- **The dual of a biproduct is a biproduct** of the duals. -/
def isBilimitFormDualComplexBicone {b : BinaryBicone K L} (hb : b.IsBilimit) :
    (J.formDualComplexBicone b).IsBilimit :=
  have := preservesBinaryBiproducts_of_preservesBiproducts J.formDualComplexFunctor
  isBinaryBilimitOfPreserves J.formDualComplexFunctor hb.op

/-! ### The bidual map -/

variable (J K) in
/-- The **bidual map** `C ⟶ DDC` of a chain complex, sending `x` of degree `p` to the functional
`f ↦ (-1)ᵖ J (f x)` on `(DC)_(-p)`, whose elements are the functionals on `C_(-(-p)) = C_p`. The
sign makes coefficient evaluation a morphism of complexes. -/
def formDualComplexEval : K ⟶ J.formDualComplex (J.formDualComplex K) where
  f p := p.negOnePow • ModuleCat.ofHom
    (J.formDualEval (K.X (-(-p))) ∘ₗ (K.XIsoOfEq (neg_neg p).symm).hom.hom)
  comm' p q hpq := by
    obtain rfl : q + 1 = p := hpq
    refine ModuleCat.hom_ext <| LinearMap.ext fun x ↦
      FormDual.ext (J := J) fun f ↦ ?_
    rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
      formDualComplex_d_apply]
    simp only [Units.smul_def, ModuleCat.hom_zsmul, LinearMap.smul_apply, ModuleCat.hom_ofHom,
      LinearMap.comp_apply, IsSMulApply.smul_apply, formDualEval_apply]
    rw [formDualMap_apply, map_zsmul, smul_smul, smul_smul]
    simp only [← LinearMap.comp_apply, ← ModuleCat.hom_comp, XIsoOfEq_hom_comp_d,
      d_comp_XIsoOfEq_hom]
    -- The three signs of the two dual differentials and of the evaluation in degree `q + 1`
    -- multiply to the sign of the evaluation in degree `q`.
    congr 1
    norm_cast
    rw [← Int.negOnePow_add, ← Int.negOnePow_add, Int.negOnePow_eq_iff]
    exact ⟨2, by omega⟩

/-- The component of the bidual map in degree `p` is `(-1)ᵖ` times coefficient evaluation, with
`C_p` read as `C_(-(-p))`. -/
theorem formDualComplexEval_f (p : ℤ) :
    (J.formDualComplexEval K).f p = p.negOnePow • ModuleCat.ofHom
      (J.formDualEval (K.X (-(-p))) ∘ₗ (K.XIsoOfEq (neg_neg p).symm).hom.hom) :=
  (rfl)

/-- The bidual map sends `x` of degree `p` to the functional `f ↦ (-1)ᵖ J (f x)`, with `x` read in
`C_(-(-p))`. -/
@[simp]
theorem formDualComplexEval_f_apply (p : ℤ) (x : K.X p) (f : (J.formDualComplex K).X (-p)) :
    ((J.formDualComplexEval K).f p).hom x f =
      p.negOnePow • J (f ((K.XIsoOfEq (neg_neg p).symm).hom.hom x)) := by
  rw [formDualComplexEval_f]
  simp [Units.smul_def]

/-- **Naturality of the bidual map.** For a morphism `φ : K ⟶ L`, the square formed by `φ`, its
double dual and the two bidual maps commutes. -/
@[reassoc]
theorem formDualComplexEval_naturality (φ : K ⟶ L) :
    φ ≫ J.formDualComplexEval L =
      J.formDualComplexEval K ≫ J.formDualComplexMap (J.formDualComplexMap φ) := by
  ext p : 1
  refine ModuleCat.hom_ext <| LinearMap.ext fun x ↦ FormDual.ext (J := J) fun f ↦ ?_
  simp only [comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [formDualComplexEval_f_apply, formDualComplexMap_f_apply, formDualComplexEval_f_apply,
    formDualComplexMap_f_apply]
  exact congr(p.negOnePow • J (f ($(XIsoOfEq_hom_naturality φ (neg_neg p).symm).hom x)))

/-- **The triangle identity.** The bidual map of the dual complex, followed by the dual of the
bidual map of `C`, is the identity of `DC`. -/
@[reassoc (attr := simp)]
theorem formDualComplexEval_comp_formDualComplexMap_formDualComplexEval :
    J.formDualComplexEval (J.formDualComplex K) ≫ J.formDualComplexMap (J.formDualComplexEval K) =
      𝟙 _ := by
  ext p : 1
  refine ModuleCat.hom_ext <| LinearMap.ext fun f ↦ FormDual.ext (J := J) fun x ↦ ?_
  simp only [comp_f, ModuleCat.hom_comp, LinearMap.comp_apply, id_f, ModuleCat.hom_id,
    LinearMap.id_apply]
  rw [formDualComplexMap_f_apply, formDualComplexEval_f_apply, formDualComplexEval_f_apply,
    formDualComplex_XIsoOfEq_hom_apply]
  simp [Units.smul_def, smul_smul, ← Units.val_mul, ← LinearMap.comp_apply, ← ModuleCat.hom_comp]

/-- The dual of the inverse bidual map is the bidual map of the dual complex. -/
@[simp]
theorem formDualComplexMap_inv_formDualComplexEval [IsIso (J.formDualComplexEval K)] :
    J.formDualComplexMap (inv (J.formDualComplexEval K)) =
      J.formDualComplexEval (J.formDualComplex K) := by
  calc
    _ = (J.formDualComplexEval (J.formDualComplex K) ≫ J.formDualComplexMap
        (J.formDualComplexEval K)) ≫ J.formDualComplexMap (inv (J.formDualComplexEval K)) := by
      rw [formDualComplexEval_comp_formDualComplexMap_formDualComplexEval, Category.id_comp]
    _ = _ := by
      rw [Category.assoc, ← formDualComplexMap_comp, IsIso.inv_hom_id,
        formDualComplexMap_id, Category.comp_id]

/-- The component of the bidual map in degree `p` is bijective exactly when coefficient evaluation
`C_p → DDC_p` is. -/
theorem bijective_formDualComplexEval_f_iff (p : ℤ) :
    Function.Bijective ((J.formDualComplexEval K).f p).hom ↔
      Function.Bijective (J.formDualEval (K.X p)) := by
  -- The component is the transport to `C_(-(-p))`, coefficient evaluation and the sign `(-1)ᵖ`.
  have hf : ⇑((J.formDualComplexEval K).f p).hom = (fun y ↦ p.negOnePow • y) ∘
      ⇑(J.formDualEval (K.X (-(-p)))) ∘ ⇑(K.XIsoOfEq (neg_neg p).symm).hom.hom :=
    funext fun x ↦ FormDual.ext (J := J) fun f ↦ (formDualComplexEval_f_apply p x f).trans <| by
      simp [Units.smul_def]
  rw [hf, (MulAction.bijective p.negOnePow).of_comp_iff',
    Function.Bijective.of_comp_iff _ (ConcreteCategory.bijective_of_isIso _)]
  have key {q : ℤ} (hq : q = p) :
      Function.Bijective (J.formDualEval (K.X q)) ↔
        Function.Bijective (J.formDualEval (K.X p)) := by
    subst hq; rfl
  exact key (neg_neg p)

/-- **The bidual map is an isomorphism exactly when coefficient evaluation is bijective on every
term.** -/
theorem isIso_formDualComplexEval_iff :
    IsIso (J.formDualComplexEval K) ↔ ∀ p, Function.Bijective (J.formDualEval (K.X p)) := by
  simp only [← bijective_formDualComplexEval_f_iff]
  refine ⟨fun _ p ↦ (ConcreteCategory.isIso_iff_bijective _).1 inferInstance, fun h ↦ ?_⟩
  have (p : ℤ) : IsIso ((J.formDualComplexEval K).f p) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (h p)
  exact HomologicalComplex.Hom.isIso_of_components _

/-- For a complex of finitely generated projective modules, the bidual map is an isomorphism of
complexes as soon as the second action identifies `R` with `End_R(M)`, for instance when `J` is
invertible. -/
theorem isIso_formDualComplexEval [∀ p, Module.Finite R (K.X p)]
    [∀ p, Module.Projective R (K.X p)] (h : Function.Bijective J.secondAction) :
    IsIso (J.formDualComplexEval K) :=
  isIso_formDualComplexEval_iff.2 fun _ ↦ J.formDualEval_bijective h

/-- When the bidual map is an isomorphism, its inverse sends a functional `y` of degree `p` on `DC`
to the element `x` of `C_p` with `J (f x) = (-1)ᵖ y f` for every functional `f` on `(DC)_(-p)`,
with `x` read in `C_(-(-p))`. -/
theorem inv_formDualComplexEval_f_apply [IsIso (J.formDualComplexEval K)] (p : ℤ)
    (y : (J.formDualComplex (J.formDualComplex K)).X p) (f : (J.formDualComplex K).X (-p)) :
    J (f ((K.XIsoOfEq (neg_neg p).symm).hom.hom (((inv (J.formDualComplexEval K)).f p).hom y))) =
      p.negOnePow • y f := by
  conv_rhs => rw [← Iso.inv_hom_id_apply (Hom.isoApp (asIso (J.formDualComplexEval K)) p) y]
  rw [Hom.isoApp_hom, Hom.isoApp_inv, asIso_hom, asIso_inv, formDualComplexEval_f_apply, smul_smul,
    Int.units_mul_self, one_smul]

/-! ### Modules in degree zero -/

section Single

variable (J) (P : ModuleCat.{v} R) {P' : ModuleCat.{v} R}

/-- **The dual of a module in degree `0`** is the coefficient dual `Hom_R(P, M)` in degree `0`. -/
def formDualComplexSingleIso :
    J.formDualComplex ((single (ModuleCat.{v} R) (down ℤ) 0).obj P) ≅
      (single (ModuleCat.{v} R) (down ℤ) 0).obj (.of R (J.FormDual P)) :=
  isoSingle _ 0 (fun i hi ↦ isZero_formDualComplex_X _
      (isZero_single_obj_X (down ℤ) 0 P (-i) (neg_ne_zero.2 hi)))
      ((J.formDualComplex _).shape _ _ (by simp)) ≪≫
    (single (ModuleCat.{v} R) (down ℤ) 0).mapIso
      { hom := ModuleCat.ofHom
          (J.formDualMap (singleObjXIsoOfEq (down ℤ) 0 P (-0) neg_zero).inv.hom)
        inv := ModuleCat.ofHom
          (J.formDualMap (singleObjXIsoOfEq (down ℤ) 0 P (-0) neg_zero).hom.hom)
        hom_inv_id := by
          rw [← ModuleCat.ofHom_comp, ← formDualMap_comp, ← ModuleCat.hom_comp, Iso.hom_inv_id]
          simp
        inv_hom_id := by
          rw [← ModuleCat.ofHom_comp, ← formDualMap_comp, ← ModuleCat.hom_comp, Iso.inv_hom_id]
          simp }

/-- The isomorphism `formDualComplexSingleIso` sends a functional on the term of degree `-0` of the
complex with `P` in degree `0` to the corresponding functional on `P`. -/
theorem formDualComplexSingleIso_hom_f_apply
    (f : (J.formDualComplex ((single (ModuleCat.{v} R) (down ℤ) 0).obj P)).X 0) (x : P) :
    (singleObjXSelf (down ℤ) 0 (ModuleCat.of R (J.FormDual P))).hom.hom
        (((J.formDualComplexSingleIso P).hom.f 0).hom f) x =
      f ((singleObjXIsoOfEq (down ℤ) 0 P (-0) neg_zero).inv.hom x) := by
  simp [formDualComplexSingleIso, single_map_f_self]

variable {P}

/-- **Naturality of the dual of a module in degree `0`.** -/
@[reassoc]
theorem formDualComplexMap_single_map_comp_formDualComplexSingleIso_hom (g : P ⟶ P') :
    J.formDualComplexMap ((single (ModuleCat.{v} R) (down ℤ) 0).map g) ≫
        (J.formDualComplexSingleIso P).hom =
      (J.formDualComplexSingleIso P').hom ≫
        (single (ModuleCat.{v} R) (down ℤ) 0).map (ModuleCat.ofHom (J.formDualMap g.hom)) := by
  refine to_single_hom_ext ((cancel_mono (singleObjXSelf (down ℤ) 0 _).hom).1 <|
    ModuleCat.hom_ext <| LinearMap.ext fun f ↦ FormDual.ext (J := J) fun x ↦ ?_)
  have h := congr($(singleObjXIsoOfEq_inv_comp_single_map_f (c := down ℤ) g (neg_zero (G := ℤ))) x)
  simp only [comp_f, single_map_f_self, ModuleCat.hom_comp, LinearMap.comp_apply] at h ⊢
  rw [formDualComplexSingleIso_hom_f_apply, formDualComplexMap_f_apply, h]
  simp only [ModuleCat.hom_ofHom, Iso.inv_hom_id_apply, formDualMap_apply]
  exact (J.formDualComplexSingleIso_hom_f_apply P' f (g.hom x)).symm

end Single

/-! ### The identity involution on a commutative ring -/

section Trivial

variable {S : Type u} [CommRing S]

variable (K : ChainComplex (ModuleCat.{u} S) ℤ)

/-- **The dual complex for the identity involution.** For the coefficient `S` with the identity
involution, the dual complex is the ordinary dual complex `ChainComplex.linearDual`, with the same
sign convention. -/
def formDualComplexTrivialIso : (trivial S S).formDualComplex K ≅ K.linearDual :=
  HomologicalComplex.Hom.isoOfComponents (fun p ↦ (formDualTrivialEquiv (K.X (-p))).toModuleIso)
    fun p q _ ↦ by
      refine ModuleCat.hom_ext (LinearMap.ext fun f ↦ LinearMap.ext fun x ↦ ?_)
      simp

@[simp]
theorem formDualComplexTrivialIso_hom_f_apply (p : ℤ) (f : ((trivial S S).formDualComplex K).X p)
    (x : K.X (-p)) : ((formDualComplexTrivialIso K).hom.f p).hom f x = f x :=
  formDualTrivialEquiv_apply f x

@[simp]
theorem formDualComplexTrivialIso_inv_f_apply (p : ℤ) (f : K.linearDual.X p) (x : K.X (-p)) :
    ((formDualComplexTrivialIso K).inv.f p).hom f x = f x :=
  formDualTrivialEquiv_symm_apply f x

end Trivial

end TauCeti.ModuleWithInvolution

namespace Homotopy

open TauCeti.ModuleWithInvolution

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
  {K L : ChainComplex (ModuleCat.{v} R) ℤ} {φ ψ : K ⟶ L}

/-- The **dual of a chain homotopy** `h` from `φ` to `ψ`: the chain homotopy from `Dφ` to `Dψ`
whose component `D(L_(-p)) → D(K_(-p-1))` is `(-1)ᵖ` times the dual of `h : K_(-p-1) → L_(-p)`. -/
def formDualComplexMap (h : Homotopy φ ψ) (J : TauCeti.ModuleWithInvolution R M) :
    Homotopy (J.formDualComplexMap φ) (J.formDualComplexMap ψ) where
  hom p q := p.negOnePow • ModuleCat.ofHom (J.formDualMap (h.hom (-q) (-p)).hom)
  zero p q hpq := by
    rw [h.zero (-q) (-p) (by simp only [down_Rel] at hpq ⊢; omega)]
    simp
  comm p := by
    have hc := h.comm (-p)
    rw [dNext_eq _ (show (down ℤ).Rel (-p) (-(p + 1)) by simp),
      prevD_eq _ (show (down ℤ).Rel (-(p - 1)) (-p) by simp only [down_Rel]; omega)] at hc
    rw [dNext_eq _ (show (down ℤ).Rel p (p - 1) by simp),
      prevD_eq _ (show (down ℤ).Rel (p + 1) p by simp), formDualComplexMap_f,
      formDualComplexMap_f, hc, formDualComplex_d, formDualComplex_d]
    simp only [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul, ← ModuleCat.ofHom_comp,
      ← formDualMap_comp, ← ModuleCat.hom_comp, ModuleCat.hom_add, formDualMap_add,
      ModuleCat.ofHom_add, ← Int.negOnePow_add]
    -- Both correction terms of the dual homotopy carry the total sign `(-1)^(2p) = 1`.
    rw [Int.negOnePow_even _ ⟨p, by ring⟩, Int.negOnePow_even _ ⟨p + 1, by ring⟩, one_smul,
      one_smul]
    abel

/-- The components of the dual of a chain homotopy. -/
theorem formDualComplexMap_hom (h : Homotopy φ ψ) (J : TauCeti.ModuleWithInvolution R M)
    (p q : ℤ) :
    (h.formDualComplexMap J).hom p q =
      p.negOnePow • ModuleCat.ofHom (J.formDualMap (h.hom (-q) (-p)).hom) :=
  (rfl)

end Homotopy

namespace HomotopyEquiv

open TauCeti.ModuleWithInvolution

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
  {K L : ChainComplex (ModuleCat.{v} R) ℤ}

/-- **The dual of a homotopy equivalence** `K ≃ L` is a homotopy equivalence `DL ≃ DK`. -/
def formDualComplex (e : HomotopyEquiv K L) (J : TauCeti.ModuleWithInvolution R M) :
    HomotopyEquiv (J.formDualComplex L) (J.formDualComplex K) where
  hom := J.formDualComplexMap e.hom
  inv := J.formDualComplexMap e.inv
  homotopyHomInvId := (Homotopy.ofEq (formDualComplexMap_comp e.inv e.hom).symm).trans <|
    (e.homotopyInvHomId.formDualComplexMap J).trans (.ofEq (formDualComplexMap_id J L))
  homotopyInvHomId := (Homotopy.ofEq (formDualComplexMap_comp e.hom e.inv).symm).trans <|
    (e.homotopyHomInvId.formDualComplexMap J).trans (.ofEq (formDualComplexMap_id J K))

@[simp]
theorem formDualComplex_hom (e : HomotopyEquiv K L) (J : TauCeti.ModuleWithInvolution R M) :
    (e.formDualComplex J).hom = J.formDualComplexMap e.hom :=
  (rfl)

@[simp]
theorem formDualComplex_inv (e : HomotopyEquiv K L) (J : TauCeti.ModuleWithInvolution R M) :
    (e.formDualComplex J).inv = J.formDualComplexMap e.inv :=
  (rfl)

end HomotopyEquiv
