/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.RingHom.Flat
public import TauCeti.Algebra.Category.ModuleCat.Projective.QuotientResolution

import Mathlib.Algebra.Category.ModuleCat.Descent
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.CategoryTheory.Monoidal.Limits.Preserves
import Mathlib.RingTheory.Flat.CategoryTheory
import Mathlib.RingTheory.Flat.Tensor
import TauCeti.Algebra.Category.ModuleCat.AB
import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
import TauCeti.Algebra.Category.ModuleCat.Monoidal.ChangeOfRings
import TauCeti.CategoryTheory.Abelian.LeftDerived
import TauCeti.CategoryTheory.Abelian.Projective.Dimension.Basic
import TauCeti.CategoryTheory.Monoidal.Tor.Basic
import TauCeti.LinearAlgebra.TensorProduct.Basic
import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension
public import TauCeti.Algebra.Homology.ModuleCat.Basic
public import TauCeti.LinearAlgebra.End.TensorProduct

/-!
# `Tor` of modules: flatness, short exact sequences and locally nilpotent endomorphisms

Let `A` be a commutative ring and `φ i` a family of endomorphisms of an `A`-module `Y` that is
locally nilpotent: every element of `Y` is killed by all sufficiently long composites of the maps
`φ i`, which is to say `⨆ d, Module.End.wordKer (fun i ↦ (φ i).hom) d = ⊤`. Then for every
`A`-module `N` and every `n`, the induced family of endomorphisms of Mathlib's
`Tor'ₙ^A(N, Y)`, the derived functor of the tensor product in its first variable, is again
locally nilpotent (`CategoryTheory.iSup_wordKer_Tor'_map_eq_top`).

Indeed `Tor'ₙ^A(N, Y)` is the homology of `P ⊗ Y` for a projective resolution `P` of `N`, with
the maps `φ i` acting through the second factor. Local nilpotence passes to tensor products
(`Module.End.iSup_wordKer_lTensor_eq_top`) and from a complex to its homology
(`HomologicalComplex.iSup_wordKer_homologyMap_eq_top`).

A typical family is that of operators lowering a grading of `Y` by `ℕ`, such as the
divided-difference operators on a polynomial ring. This is how the divided-difference argument
for the invariants of a reflection group reaches `Tor'` without a grading on `Tor'` itself.

The vanishing of `Tor'₁^A(N, M)` for all `N` implies that `M` is flat
(`ModuleCat.flat_of_isZero_Tor'_one`). It suffices to apply this vanishing to `N = A ⧸ I`:
a projective resolution of `I`, augmented by its inclusion into `A`, computes this `Tor'₁`
and detects injectivity of `I ⊗ M → A ⊗ M`.

Mathlib's `Tor`, which derives the second variable, is computed by `X ⊗ P` for a projective
resolution `P` of `M`. The terms of `P` are flat, so a short exact sequence
`0 → X₁ → X₂ → X₃ → 0` gives a short exact sequence of complexes `Xᵢ ⊗ P`, and its long exact
homology sequence relates the groups `Torₙ(Xᵢ, M)`. We record the vanishing statements it gives:
`Torₙ(X₁, M)` vanishes with `Torₙ₊₁(X₃, M)` and `Torₙ(X₂, M)`
(`CategoryTheory.ShortComplex.ShortExact.isZero_Tor_X₁`), `Torₙ(X₂, M)` vanishes with `Torₙ(X₁, M)`
and `Torₙ(X₃, M)` (`CategoryTheory.ShortComplex.ShortExact.isZero_Tor_X₂`), in particular
`Torₙ(X × Y, M)` vanishes with `Torₙ(X, M)` and `Torₙ(Y, M)` (`ModuleCat.isZero_Tor_prod`),
`Torₙ₊₁(X₃, M)` vanishes with `Torₙ₊₁(X₂, M)` and `Torₙ(X₁, M)`
(`CategoryTheory.ShortComplex.ShortExact.isZero_Tor_succ_X₃`), `Tor₁(X₃, M)` vanishes with
`Tor₁(X₂, M)` when `X₁ ⊗ M → X₂ ⊗ M` is injective
(`CategoryTheory.ShortComplex.ShortExact.isZero_Tor_one_X₃`), and conversely the vanishing of
`Tor₁(X₃, M)` makes `X₁ ⊗ M → X₂ ⊗ M` injective
(`CategoryTheory.ShortComplex.ShortExact.rTensor_injective_of_isZero_Tor_one`). Hence `B ⊗[A] M` is
flat over an `A`-algebra `B` when `Tor₁(B ⧸ J, M)` vanishes for every ideal `J` of `B`
(`ModuleCat.flat_baseChange_of_forall_isZero_Tor_one`). Flat modules have
vanishing higher `Tor` (`ModuleCat.isZero_Tor_succ_of_flat`), and `Torₙ₊₁(X ⧸ N, M)` vanishes when
`N` is a directed union of submodules `Nᵢ` with `Torₙ₊₁(X ⧸ Nᵢ, M) = 0`
(`ModuleCat.isZero_Tor_succ_quotient_iSup`), since an element of `N ⊗ P` already comes from a
finitely generated submodule of `N`.

`Tor` vanishing is invariant under flat base change: for a flat ring homomorphism `f : A →+* B`,
a `B`-module `M` and an `A`-module `N`, `Torₙ^A(M, N)` vanishes exactly when
`Torₙ^B(M, B ⊗[A] N)` does (`ModuleCat.isZero_Tor_restrictScalars_iff`). Extension of scalars
along `f` carries a projective resolution of `N` to one of `B ⊗[A] N`, and
`M ⊗[B] (B ⊗[A] -) ≅ M ⊗[A] -` (`ModuleCat.extendScalarsCompTensorLeftIso`). Along a ring
homomorphism `f : A →+* B` whose restriction of scalars is full, such as a surjection or a
localization, the vanishing of `Tor_{k+1}^A(B, B)` for `k ≤ n` implies the vanishing of
`Tor_{n+1}^A(M, B)` for every `B`-module `M` (`ModuleCat.isZero_Tor_succ_restrictScalars`), by
dimension shifting along projective presentations over `B`.

## References

* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics 38, Cambridge University Press (1994), Section 2.4, for left derived functors
  computed from a projective resolution, and Section 3.2 for `Tor` and flatness.
-/

public section

namespace CategoryTheory

open MonoidalCategory

universe u

variable {A : Type u} [CommRing A]

/-- **`Tor'` preserves local nilpotence in its underived variable.** If every element of an
`A`-module `Y` is killed by all sufficiently long composites of the endomorphisms `φ i`, then every
element of `Tor'ₙ^A(N, Y)` is killed by all sufficiently long composites of the induced
endomorphisms. -/
theorem iSup_wordKer_Tor'_map_eq_top (N : ModuleCat.{u} A) {Y : ModuleCat.{u} A} {ι : Type*}
    (φ : ι → (Y ⟶ Y)) (h : ⨆ d, Module.End.wordKer (fun i ↦ (φ i).hom) d = ⊤) (n : ℕ) :
    ⨆ d, Module.End.wordKer (fun i ↦ (((Tor' (ModuleCat.{u} A) n).obj N).map (φ i)).hom) d =
      ⊤ := by
  let P := projectiveResolution N
  let F := (tensoringRight (ModuleCat.{u} A)).obj Y
  -- `Tor'ₙ(N, Y)` is the homology of `P ⊗ Y`, on which `φ i` acts by the chain map `P ◁ φ i`.
  let ψ (i : ι) := (NatTrans.mapHomologicalComplex ((tensoringRight _).map (φ i)) _).app P.complex
  have hψ (i : ι) : ((ψ i).f n).hom = (φ i).hom.lTensor (P.complex.X n) := by
    simp [ψ, ModuleCat.hom_whiskerLeft]
  have hP := HomologicalComplex.iSup_wordKer_homologyMap_eq_top ((F.mapHomologicalComplex _).obj
    P.complex) n ψ (by simpa only [hψ] using Module.End.iSup_wordKer_lTensor_eq_top _ h)
  refine Module.End.iSup_wordKer_eq_top_of_surjective (fun i ↦ ?_)
    ((ModuleCat.epi_iff_surjective (P.isoLeftDerivedObj F n).inv).1 inferInstance) hP
  -- The action of `φ i` on `Tor'ₙ(N, Y) = Lₙ(- ⊗ Y)(N)` is computed by the resolution `P`.
  have key : HomologicalComplex.homologyMap (ψ i) n ≫ (P.isoLeftDerivedObj F n).inv =
      (P.isoLeftDerivedObj F n).inv ≫
        (NatTrans.leftDerived ((tensoringRight _).map (φ i)) n).app N := by
    rw [P.leftDerived_app_eq _ n, Iso.inv_hom_id_assoc, HomologicalComplex.homologyFunctor_map]
  rw [Tor'_obj_map]
  -- `Tor'ₙ(N, Y)` is by definition (`Tor'_obj_obj`) the object `Lₙ(- ⊗ Y)(N)` of `key`, and
  -- composition in `ModuleCat` is composition of linear maps (`ModuleCat.hom_comp`).
  exact congrArg ModuleCat.Hom.hom key

end CategoryTheory

namespace ModuleCat

open CategoryTheory Limits MonoidalCategory
open scoped TensorProduct

universe u

variable {A : Type u} [CommRing A]

/-- A module is flat if its first `Tor'` with every module vanishes. -/
theorem flat_of_isZero_Tor'_one (M : ModuleCat.{u} A)
    (h : ∀ N : ModuleCat.{u} A, IsZero (((Tor' (ModuleCat.{u} A) 1).obj N).obj M)) :
    Module.Flat A M := by
  rw [Module.Flat.iff_rTensor_injective']
  intro I
  let P := projectiveResolution (ModuleCat.of A I)
  let p : P.complex.X 0 ⟶ ModuleCat.of A I :=
    P.π.f 0 ≫ (HomologicalComplex.singleObjXSelf _ 0 _).hom
  let Q := I.quotientProjectiveResolution
  let F := tensorRight M
  have hzero : IsZero (((F.mapHomologicalComplex _).obj Q.complex).homology 1) :=
    (h (ModuleCat.of A (A ⧸ I))).of_iso (Q.isoLeftDerivedObj F 1).symm
  have hex := (HomologicalComplex.exactAt_iff_isZero_homology _ _).2 hzero
  rw [HomologicalComplex.exactAt_iff' _ 2 1 0 (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff] at hex
  -- Identify the local resolution `Q` through its public characteristic equation.
  rw [show Q.complex = _ from I.quotientProjectiveResolution_complex] at hex
  -- The augmented complex starts with the chosen resolution of `I` followed by `A`.
  -- Tensoring these two differentials is `LinearMap.rTensor`.
  change ∀ y : (P.complex.X 0) ⊗[A] M,
    ((I.subtype.comp p.hom).rTensor M) y = 0 →
    ∃ z : (P.complex.X 1) ⊗[A] M,
      ((P.complex.d 1 0).hom.rTensor M) z = y at hex
  have hp : Function.Surjective (p.hom.rTensor M) :=
    LinearMap.rTensor_surjective M ((ModuleCat.epi_iff_surjective p).1 inferInstance)
  have hdp' : P.complex.d 1 0 ≫ p = 0 := by
    simp only [p, ← Category.assoc, P.complex_d_comp_π_f_zero, zero_comp]
  have hdp : p.hom.comp (P.complex.d 1 0).hom = 0 :=
    congrArg ModuleCat.Hom.hom hdp'
  apply LinearMap.ker_eq_bot.1
  apply (Submodule.eq_bot_iff _).2
  intro x hx
  obtain ⟨y, rfl⟩ := hp x
  obtain ⟨z, hz⟩ := hex y (by
    rw [LinearMap.rTensor_comp_apply]
    exact hx)
  rw [← hz, ← LinearMap.rTensor_comp_apply, hdp]
  simp

end ModuleCat

/-! ### `Tor` along short exact sequences in the first variable -/

namespace ModuleCat

open CategoryTheory Limits MonoidalCategory
open scoped TensorProduct

universe u

variable {A : Type u} [CommRing A] {M : ModuleCat.{u} A}

/-- The complex `X ⊗ P` for a projective resolution `P` of `M`; its homology is `Tor(X, M)`. -/
private abbrev tensorResolution (P : ProjectiveResolution M) (X : ModuleCat.{u} A) :
    ChainComplex (ModuleCat.{u} A) ℕ :=
  (((tensoringLeft _).obj X).mapHomologicalComplex _).obj P.complex

private lemma isZero_Tor_iff (P : ProjectiveResolution M) (X : ModuleCat.{u} A) (n : ℕ) :
    IsZero (((Tor (ModuleCat.{u} A) n).obj X).obj M) ↔
      IsZero ((tensorResolution P X).homology n) :=
  ⟨fun h ↦ h.of_iso (P.isoLeftDerivedObj _ n).symm, fun h ↦ h.of_iso (P.isoLeftDerivedObj _ n)⟩

/-- Tensoring a short complex with a projective resolution, term by term. -/
private abbrev tensorResolutionShortComplex (P : ProjectiveResolution M)
    (S : ShortComplex (ModuleCat.{u} A)) : ShortComplex (ChainComplex (ModuleCat.{u} A) ℕ) :=
  ShortComplex.mk ((NatTrans.mapHomologicalComplex ((tensoringLeft _).map S.f) _).app P.complex)
    ((NatTrans.mapHomologicalComplex ((tensoringLeft _).map S.g) _).app P.complex) (by
      ext n : 2
      simp [← comp_whiskerRight])

/-- The terms of a projective resolution are flat, so tensoring them with a short exact sequence
gives a short exact sequence of complexes. -/
private lemma shortExact_tensorResolutionShortComplex (P : ProjectiveResolution M)
    {S : ShortComplex (ModuleCat.{u} A)} (hS : S.ShortExact) :
    (tensorResolutionShortComplex P S).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦ ?_
  have : Module.Flat A (P.complex.X n) := Module.Flat.of_projective
  refine .mk' (Module.Flat.rTensor_shortComplex_exact _ S hS.exact) ?_ ?_
  · rw [ModuleCat.mono_iff_injective]
    exact Module.Flat.rTensor_preserves_injective_linearMap _
      ((ModuleCat.mono_iff_injective _).1 hS.mono_f)
  · rw [ModuleCat.epi_iff_surjective]
    exact LinearMap.rTensor_surjective _ ((ModuleCat.epi_iff_surjective _).1 hS.epi_g)

/-- `Tor_{n+1}(X, M)` vanishes exactly when `X ⊗ P` is exact in degree `n + 1`. -/
private lemma isZero_Tor_succ_iff (P : ProjectiveResolution M) (X : ModuleCat.{u} A) (n : ℕ) :
    IsZero (((Tor (ModuleCat.{u} A) (n + 1)).obj X).obj M) ↔
      ∀ y : (X ⊗ P.complex.X (n + 1) : ModuleCat.{u} A),
        (P.complex.d (n + 1) n).hom.lTensor X y = 0 →
        ∃ z : (X ⊗ P.complex.X (n + 2) : ModuleCat.{u} A),
          (P.complex.d (n + 2) (n + 1)).hom.lTensor X z = y := by
  rw [isZero_Tor_iff P, ← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  simp only [HomologicalComplex.shortComplexFunctor'_obj_X₁,
    HomologicalComplex.shortComplexFunctor'_obj_X₂, HomologicalComplex.shortComplexFunctor'_obj_f,
    HomologicalComplex.shortComplexFunctor'_obj_g, Functor.mapHomologicalComplex_obj_X,
    Functor.mapHomologicalComplex_obj_d, curriedTensor_obj_obj, curriedTensor_obj_map,
    hom_whiskerLeft]

/-- **Flat modules are `Tor`-acyclic.** If `X` is flat, then `Tor_{n+1}(X, M) = 0` for every
module `M`. -/
theorem isZero_Tor_succ_of_flat (X M : ModuleCat.{u} A) [Module.Flat A X] (n : ℕ) :
    IsZero (((Tor (ModuleCat.{u} A) (n + 1)).obj X).obj M) :=
  Functor.isZero_leftDerived_succ ((tensoringLeft _).obj X) M n

/-- **`Tor` of a quotient by a directed union.** If `N` is a directed family of submodules of `X`
and `Tor_{n+1}(X ⧸ N i, M)` vanishes for every `i`, then `Tor_{n+1}(X ⧸ ⨆ i, N i, M)` vanishes. -/
theorem isZero_Tor_succ_quotient_iSup {X : ModuleCat.{u} A} {ι : Type*} [Nonempty ι]
    {N : ι → Submodule A X} (hN : Directed (· ≤ ·) N) (n : ℕ)
    (h : ∀ i, IsZero (((Tor (ModuleCat.{u} A) (n + 1)).obj (of A (X ⧸ N i))).obj M)) :
    IsZero (((Tor (ModuleCat.{u} A) (n + 1)).obj (of A (X ⧸ ⨆ i, N i))).obj M) := by
  let P := CategoryTheory.projectiveResolution M
  set K := ⨆ i, N i
  simp only [isZero_Tor_succ_iff P] at h ⊢
  set d₁ := (P.complex.d (n + 1) n).hom
  set d₂ := (P.complex.d (n + 2) (n + 1)).hom
  intro y hy
  -- Lift `y` to `X ⊗ P`; its boundary comes from `K ⊗ P`, hence from `N₀ ⊗ P` for a finitely
  -- generated `N₀ ≤ K`, and `N₀` lies in a single `N i`.
  obtain ⟨y, rfl⟩ := LinearMap.rTensor_surjective _ K.mkQ_surjective y
  have hy' : K.mkQ.rTensor _ (d₁.lTensor X y) = 0 := by
    rwa [← LinearMap.lTensor_rTensor_comm]
  obtain ⟨t, ht⟩ := (rTensor_exact _ (LinearMap.exact_subtype_mkQ K)
    K.mkQ_surjective _).1 hy'
  obtain ⟨N₀, hN₀, hle, t, rfl⟩ := Submodule.exists_fg_le_eq_rTensor_inclusion t
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := (isCompactElement_iff_le_of_directed_sSup_le _).1
    ((Submodule.fg_iff_compact N₀).1 hN₀) (Set.range N) (Set.range_nonempty N)
    hN.directedOn_range (by rwa [sSup_range])
  -- In `(X ⧸ N i) ⊗ P` the image of `y` is a cycle, hence a boundary.
  obtain ⟨z, hz⟩ := h i ((N i).mkQ.rTensor _ y) (by
    rw [LinearMap.lTensor_rTensor_comm, ← ht]
    have h0 : (N i).mkQ ∘ₗ K.subtype ∘ₗ Submodule.inclusion hle = 0 := by
      ext x
      exact (Submodule.Quotient.mk_eq_zero _).2 (hi x.property)
    simp only [← LinearMap.rTensor_comp_apply, h0, LinearMap.rTensor_zero, LinearMap.zero_apply])
  refine ⟨(Submodule.factor (le_iSup N i)).rTensor _ z, ?_⟩
  rw [LinearMap.lTensor_rTensor_comm, hz, ← LinearMap.rTensor_comp_apply, Submodule.factor_comp_mk]

end ModuleCat

namespace CategoryTheory.ShortComplex.ShortExact

open Limits MonoidalCategory ModuleCat

universe u

variable {A : Type u} [CommRing A] {S : ShortComplex (ModuleCat.{u} A)} (hS : S.ShortExact)
  (M : ModuleCat.{u} A)

include hS

/-- **Dimension shifting to the kernel for `Tor` in the first variable**: for a short exact
sequence `0 → X₁ → X₂ → X₃ → 0`, if `Tor_{n+1}(X₃, M)` and `Tor_n(X₂, M)` vanish then so does
`Tor_n(X₁, M)`. -/
theorem isZero_Tor_X₁ {n : ℕ}
    (h₃ : IsZero (((Tor (ModuleCat.{u} A) (n + 1)).obj S.X₃).obj M))
    (h₂ : IsZero (((Tor (ModuleCat.{u} A) n).obj S.X₂).obj M)) :
    IsZero (((Tor (ModuleCat.{u} A) n).obj S.X₁).obj M) := by
  let P := CategoryTheory.projectiveResolution M
  have hT := shortExact_tensorResolutionShortComplex P hS
  rw [isZero_Tor_iff P] at h₃ h₂ ⊢
  exact (hT.homology_exact₁ (n + 1) n rfl).isZero_X₂ (h₃.eq_of_src _ _) (h₂.eq_of_tgt _ _)

/-- **`Tor` is half exact in the first variable**: for a short exact sequence
`0 → X₁ → X₂ → X₃ → 0`, if `Tor_n(X₁, M)` and `Tor_n(X₃, M)` vanish then so does `Tor_n(X₂, M)`. -/
theorem isZero_Tor_X₂ {n : ℕ} (h₁ : IsZero (((Tor (ModuleCat.{u} A) n).obj S.X₁).obj M))
    (h₃ : IsZero (((Tor (ModuleCat.{u} A) n).obj S.X₃).obj M)) :
    IsZero (((Tor (ModuleCat.{u} A) n).obj S.X₂).obj M) := by
  let P := CategoryTheory.projectiveResolution M
  have hT := shortExact_tensorResolutionShortComplex P hS
  rw [isZero_Tor_iff P] at h₁ h₃ ⊢
  exact (hT.homology_exact₂ n).isZero_X₂ (h₁.eq_of_src _ _) (h₃.eq_of_tgt _ _)

/-- **Dimension shifting for `Tor` in the first variable**: for a short exact sequence
`0 → X₁ → X₂ → X₃ → 0`, if `Tor_{n+1}(X₂, M)` and `Tor_n(X₁, M)` vanish then so does
`Tor_{n+1}(X₃, M)`. -/
theorem isZero_Tor_succ_X₃ {n : ℕ}
    (h₂ : IsZero (((Tor (ModuleCat.{u} A) (n + 1)).obj S.X₂).obj M))
    (h₁ : IsZero (((Tor (ModuleCat.{u} A) n).obj S.X₁).obj M)) :
    IsZero (((Tor (ModuleCat.{u} A) (n + 1)).obj S.X₃).obj M) := by
  let P := CategoryTheory.projectiveResolution M
  have hT := shortExact_tensorResolutionShortComplex P hS
  rw [isZero_Tor_iff P] at h₁ h₂ ⊢
  exact (hT.homology_exact₃ (n + 1) n rfl).isZero_X₂ (h₂.eq_of_src _ _) (h₁.eq_of_tgt _ _)

omit hS in
/-- In degree zero, the homology of `X ⊗ P` is isomorphic to `X ⊗ M` through
`fromLeftDerivedZero'`, so `H₀(S.f ⊗ P)` is a monomorphism precisely when `S.f ⊗ M` is
injective. -/
private lemma mono_homologyMap_zero_iff (P : ProjectiveResolution M) :
    Mono (HomologicalComplex.homologyMap (tensorResolutionShortComplex P S).f 0) ↔
      Function.Injective (S.f.hom.rTensor M) := by
  let e (X : ModuleCat.{u} A) : (tensorResolution P X).homology 0 ⟶ X ⊗ M :=
    (tensorResolution P X).homologyι 0 ≫ P.fromLeftDerivedZero' ((tensoringLeft _).obj X)
  have he (X : ModuleCat.{u} A) : IsIso (e X) := by
    have : IsIso ((tensorResolution P X).homologyι 0) :=
      (ChainComplex.isoHomologyι₀ (tensorResolution P X)).isIso_hom
    have : IsIso (P.fromLeftDerivedZero' ((tensoringLeft _).obj X)) :=
      inferInstanceAs (IsIso (P.fromLeftDerivedZero' (tensorLeft X)))
    exact IsIso.comp_isIso
  have key : HomologicalComplex.homologyMap (tensorResolutionShortComplex P S).f 0 ≫ e S.X₂ =
      e S.X₁ ≫ S.f ▷ M := by
    simp only [e, HomologicalComplex.homologyι_naturality_assoc, Category.assoc]
    congr 1
    rw [← cancel_epi (HomologicalComplex.pOpcycles _ 0)]
    simp only [HomologicalComplex.p_opcyclesMap_assoc,
      ProjectiveResolution.pOpcycles_comp_fromLeftDerivedZero',
      ProjectiveResolution.pOpcycles_comp_fromLeftDerivedZero'_assoc]
    -- `(tensoringLeft _).obj X` acts on morphisms by whiskering on the left with `X`.
    exact (whisker_exchange S.f (P.π.f 0)).symm
  have hmono : Mono (HomologicalComplex.homologyMap (tensorResolutionShortComplex P S).f 0) ↔
      Mono (S.f ▷ M) := by
    refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
    · have : Mono (inv (e S.X₁) ≫ e S.X₁ ≫ S.f ▷ M) := key ▸ inferInstance
      rwa [IsIso.inv_hom_id_assoc] at this
    · have : Mono (HomologicalComplex.homologyMap (tensorResolutionShortComplex P S).f 0 ≫
          e S.X₂) := key.symm ▸ inferInstance
      exact mono_of_mono _ (e S.X₂)
  simpa [ModuleCat.mono_iff_injective, ModuleCat.hom_whiskerRight] using hmono

/-- **`Tor₁` of a cokernel**: for a short exact sequence `0 → X₁ → X₂ → X₃ → 0`, if
`Tor₁(X₂, M)` vanishes and `X₁ ⊗ M → X₂ ⊗ M` is injective, then `Tor₁(X₃, M)` vanishes. -/
theorem isZero_Tor_one_X₃ (h₂ : IsZero (((Tor (ModuleCat.{u} A) 1).obj S.X₂).obj M))
    (h₁ : Function.Injective (S.f.hom.rTensor M)) :
    IsZero (((Tor (ModuleCat.{u} A) 1).obj S.X₃).obj M) := by
  let P := CategoryTheory.projectiveResolution M
  have hT := shortExact_tensorResolutionShortComplex P hS
  rw [isZero_Tor_iff P] at h₂ ⊢
  have := (mono_homologyMap_zero_iff M P).2 h₁
  have hδ : hT.δ 1 0 rfl = 0 := (hT.homology_exact₁ 1 0 rfl).mono_g_iff.1 this
  exact (hT.homology_exact₃ 1 0 rfl).isZero_X₂ (h₂.eq_of_src _ _) hδ

/-- **Injectivity of a tensor product from `Tor₁` of the cokernel**: for a short exact sequence
`0 → X₁ → X₂ → X₃ → 0`, if `Tor₁(X₃, M)` vanishes then `X₁ ⊗ M → X₂ ⊗ M` is injective. -/
theorem rTensor_injective_of_isZero_Tor_one
    (h₃ : IsZero (((Tor (ModuleCat.{u} A) 1).obj S.X₃).obj M)) :
    Function.Injective (S.f.hom.rTensor M) := by
  let P := CategoryTheory.projectiveResolution M
  have hT := shortExact_tensorResolutionShortComplex P hS
  rw [isZero_Tor_iff P] at h₃
  exact (mono_homologyMap_zero_iff M P).1
    ((hT.homology_exact₁ 1 0 rfl).mono_g_iff.2 (h₃.eq_of_src _ _))

end CategoryTheory.ShortComplex.ShortExact

namespace ModuleCat

open CategoryTheory Limits

universe u

variable {A : Type u} [CommRing A]

/-- **`Tor` of a product**: if `Torₙ(X, M)` and `Torₙ(Y, M)` vanish then so does
`Torₙ(X × Y, M)`, by half exactness along `0 → X → X × Y → Y → 0`. -/
theorem isZero_Tor_prod {X Y : ModuleCat.{u} A} (M : ModuleCat.{u} A) {n : ℕ}
    (hX : IsZero (((Tor (ModuleCat.{u} A) n).obj X).obj M))
    (hY : IsZero (((Tor (ModuleCat.{u} A) n).obj Y).obj M)) :
    IsZero (((Tor (ModuleCat.{u} A) n).obj (of A (X × Y))).obj M) :=
  (shortComplex_shortExact
    (shortComplexOfCompEqZero (LinearMap.inl A X Y) (LinearMap.snd A X Y)
      (LinearMap.snd_comp_inl _ _ _))
    Function.Exact.inl_snd LinearMap.inl_injective LinearMap.snd_surjective).isZero_Tor_X₂ M hX hY

open TensorProduct in
/-- **Flatness of a base change from `Tor₁`**: let `B` be an `A`-algebra and `M` an `A`-module. If
`Tor₁^A(B ⧸ J, M)` vanishes for every ideal `J` of `B`, then `B ⊗[A] M` is flat over `B`. -/
theorem flat_baseChange_of_forall_isZero_Tor_one {B : Type u} [CommRing B] [Algebra A B]
    (M : ModuleCat.{u} A)
    (h : ∀ J : Ideal B, IsZero (((Tor (ModuleCat.{u} A) 1).obj (of A (B ⧸ J))).obj M)) :
    Module.Flat B (B ⊗[A] M) := by
  refine Module.Flat.iff_rTensor_injective'.2 fun J ↦ ?_
  have hS : (shortComplexOfCompEqZero (J.subtype.restrictScalars A) (J.mkQ.restrictScalars A)
      (LinearMap.ext fun x : J ↦ (Submodule.Quotient.mk_eq_zero J).2 x.property)).ShortExact :=
    shortComplex_shortExact _ (LinearMap.exact_subtype_mkQ J) J.injective_subtype J.mkQ_surjective
  exact (LinearMap.injective_rTensor_iff_injective_rTensor_restrictScalars M J.subtype).2
    (hS.rTensor_injective_of_isZero_Tor_one M (h J))

end ModuleCat

/-! ### Flat base change -/

namespace ModuleCat

open CategoryTheory Limits MonoidalCategory

universe u

variable {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)

/-- **Flat base change for the vanishing of `Tor`.** For a flat ring homomorphism `f : A →+* B`, a
`B`-module `M` and an `A`-module `N`, `Torₙ^A(M, N)` vanishes exactly when `Torₙ^B(M, B ⊗[A] N)`
vanishes. -/
theorem isZero_Tor_restrictScalars_iff (hf : f.Flat) (M : ModuleCat.{u} B) (N : ModuleCat.{u} A)
    (n : ℕ) :
    IsZero (((Tor (ModuleCat.{u} A) n).obj ((restrictScalars f).obj M)).obj N) ↔
      IsZero (((Tor (ModuleCat.{u} B) n).obj M).obj ((extendScalars f).obj N)) := by
  -- Flatness makes extension of scalars exact, and as a left adjoint of the exact restriction of
  -- scalars it preserves projectives, so it carries projective resolutions to projective
  -- resolutions.
  have := preservesFiniteLimits_extendScalars_of_flat hf
  have : PreservesColimitsOfSize.{0, 0} (extendScalars.{u, u, u} f) :=
    (extendRestrictScalarsAdj.{u, u, u} f).leftAdjoint_preservesColimits
  have : PreservesFiniteColimits (extendScalars.{u, u, u} f) :=
    PreservesColimitsOfSize.preservesFiniteColimits _
  have : (extendScalars.{u, u, u} f).PreservesProjectiveObjects :=
    Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms
      (extendRestrictScalarsAdj.{u, u, u} f)
  let Q := projectiveResolution N
  let Q' := (extendScalars.{u, u, u} f).mapProjectiveResolution Q
  rw [isZero_Tor_iff Q, isZero_Tor_iff Q', ← HomologicalComplex.exactAt_iff_isZero_homology,
    ← HomologicalComplex.exactAt_iff_isZero_homology]
  -- Restricting scalars in `M ⊗[B] (B ⊗[A] Q)` gives `M ⊗[A] Q`, and restriction of scalars is
  -- exact and faithful, so it neither creates nor destroys exactness.
  let e : ((restrictScalars.{u} f).mapHomologicalComplex _).obj (tensorResolution Q' M) ≅
      tensorResolution Q ((restrictScalars f).obj M) :=
    HomologicalComplex.Hom.isoOfComponents
      (fun k ↦ (extendScalarsCompTensorLeftIso f M).app (Q.complex.X k))
      fun i j _ ↦ ((extendScalarsCompTensorLeftIso f M).hom.naturality (Q.complex.d i j)).symm
  have hR : (((restrictScalars.{u} f).mapHomologicalComplex _).obj
      (tensorResolution Q' M)).ExactAt n ↔ (tensorResolution Q' M).ExactAt n :=
    ((tensorResolution Q' M).sc n).exact_map_iff_of_faithful (restrictScalars.{u} f)
  rw [← hR]
  exact ⟨fun h ↦ h.of_iso e.symm, fun h ↦ h.of_iso e⟩

/-- If `Torₙ^A(B, N) = 0` along `f : A →+* B`, then `Torₙ^A(P, N) = 0` for every projective
`B`-module `P`: `P` is a retract of a free `B`-module, and restriction of scalars and `Torₙ^A(-, N)`
preserve coproducts and retracts. -/
theorem isZero_Tor_restrictScalars_of_projective (P : ModuleCat.{u} B) [Projective P]
    (N : ModuleCat.{u} A) (n : ℕ)
    (h : IsZero (((Tor (ModuleCat.{u} A) n).obj ((restrictScalars f).obj (of B B))).obj N)) :
    IsZero (((Tor (ModuleCat.{u} A) n).obj ((restrictScalars f).obj P)).obj N) := by
  let π : (∐ fun _ : P ↦ of B B) ⟶ P :=
    Sigma.desc fun p ↦ ofHom (LinearMap.toSpanSingleton B P p)
  have : Epi π := by
    rw [ModuleCat.epi_iff_surjective]
    intro p
    refine ⟨Sigma.ι (fun _ : P ↦ of B B) p (1 : B), ?_⟩
    simp [π]
  let r : Retract P (∐ fun _ : P ↦ of B B) :=
    ⟨Projective.factorThru (𝟙 P) π, π, Projective.factorThru_comp (𝟙 P) π⟩
  have hcoprod : IsZero (((Tor (ModuleCat.{u} A) n).obj
      ((restrictScalars.{u} f).obj (∐ fun _ : P ↦ of B B))).obj N) :=
    isZero_Tor_of_isColimit
      (isColimitOfPreserves (restrictScalars.{u} f) (coproductIsCoproduct _)) N fun _ ↦ h
  exact hcoprod.of_mono (r.map (restrictScalars.{u} f ⋙ (Tor (ModuleCat.{u} A) n).flip.obj N)).i

/-- **Homological epimorphism criterion for `Tor`.** Let `f : A →+* B` be a ring homomorphism
whose restriction of scalars is full, for instance a surjective homomorphism or a localization. If
`Tor_{k+1}^A(B, B) = 0` for all `k ≤ n`, then `Tor_{n+1}^A(M, B) = 0` for every `B`-module `M`. -/
theorem isZero_Tor_succ_restrictScalars [(restrictScalars.{u} f).Full] (M : ModuleCat.{u} B)
    {n : ℕ}
    (h : ∀ k ≤ n, IsZero (((Tor (ModuleCat.{u} A) (k + 1)).obj
      ((restrictScalars f).obj (of B B))).obj ((restrictScalars f).obj (of B B)))) :
    IsZero (((Tor (ModuleCat.{u} A) (n + 1)).obj ((restrictScalars f).obj M)).obj
      ((restrictScalars f).obj (of B B))) := by
  induction n generalizing M with
  | zero =>
    have hS := Projective.kernelShortComplex_shortExact M
    have hS' : ((Projective.kernelShortComplex M).map (restrictScalars.{u} f)).ShortExact :=
      hS.map_of_exact (restrictScalars.{u} f)
    refine hS'.isZero_Tor_one_X₃ _
      (isZero_Tor_restrictScalars_of_projective f _ _ 1 (h 0 le_rfl)) ?_
    let B₁ := (𝟙_ (ModuleCat.{u} B))
    suffices Mono ((restrictScalars.{u} f).map (Projective.kernelShortComplex M).f ▷
        (restrictScalars.{u} f).obj B₁) from (ModuleCat.mono_iff_injective _).mp this
    -- Under `μ : X|_A ⊗[A] B|_A ≅ (X ⊗[B] B)|_A`, `S'.f ▷ B|_A` corresponds to `(S.f ▷ B)|_A`,
    -- which is isomorphic to `S.f|_A` via the right unitor and hence monic.
    have : Mono ((Projective.kernelShortComplex M).f ▷ B₁) := by
      have := hS.mono_f
      have : Mono (((Projective.kernelShortComplex M).f ▷ B₁) ≫ (ρ_ _).hom) := by
        rw [MonoidalCategory.rightUnitor_naturality]
        infer_instance
      exact mono_of_mono _ (ρ_ _).hom
    have hμ := Functor.LaxMonoidal.μ_natural_left (restrictScalars.{u} f)
      (Projective.kernelShortComplex M).f B₁
    have : Mono (((restrictScalars.{u} f).map (Projective.kernelShortComplex M).f ▷
        (restrictScalars.{u} f).obj B₁) ≫
          Functor.LaxMonoidal.μ (restrictScalars.{u} f) _ B₁) := by
      rw [hμ]
      infer_instance
    exact mono_of_mono _ (Functor.LaxMonoidal.μ (restrictScalars.{u} f) _ B₁)
  | succ n ih =>
    have hS := Projective.kernelShortComplex_shortExact M
    have hS' : ((Projective.kernelShortComplex M).map (restrictScalars.{u} f)).ShortExact :=
      hS.map_of_exact (restrictScalars.{u} f)
    exact hS'.isZero_Tor_succ_X₃ _
      (isZero_Tor_restrictScalars_of_projective f _ _ (n + 2) (h (n + 1) le_rfl))
      (ih _ fun k hk ↦ h k (Nat.le_succ_of_le hk))

end ModuleCat
