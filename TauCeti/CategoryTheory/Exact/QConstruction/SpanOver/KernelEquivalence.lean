/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.FiberedCategory.Cocartesian
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.Homotopy
public import TauCeti.CategoryTheory.Abelian.SerreClass.MorphismProperty
public import TauCeti.CategoryTheory.Exact.QConstruction.SpanOver.Kernel
import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.TheoremA
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.CategoryTheory.Abelian.ImageSubobject
import TauCeti.CategoryTheory.Abelian.Subobject
import TauCeti.CategoryTheory.FiberedCategory.Fibered.CostructuredArrow
import TauCeti.CategoryTheory.ObjectProperty.Kernels
import TauCeti.CategoryTheory.Subobject.Image

/-!
# The kernel functor is a homotopy equivalence

Let `P` be a Serre class of an abelian category `A`, and `N` an object of `A`. We show that the
kernel functor `SpanOver.kernelFunctor : SpanOver (abelian A) W N ⥤ Q(P)`, which sends a morphism
`h : X ⟶ N` in `W` to its kernel, induces a homotopy equivalence of classifying spaces, when `W` is

* the class of epimorphisms with kernel in `P`, or
* the class of isomorphisms modulo `P`, that is, of morphisms with kernel and cokernel in `P`.

The inclusion of the first category in the second is therefore a homotopy equivalence, and so is the
functor `SpanOver.map g` given by composition with an isomorphism `g : N ⟶ N'` modulo `P`. These are
steps in the proof of the localization theorem for the K-theory of `A`, `P` and `A / P`.

## The proof

Quillen and Weibel first treat epimorphisms, and then write the second category as a union over the
subobjects of `N` with cokernel in `P`. We give one argument for both classes. All it uses of `W` is
that the morphisms in `W` have kernels in `P`, that `W` contains the identity of `N`, and that
whether a morphism to `N` with kernel in `P` belongs to `W` depends only on its image.

By Quillen's Theorem A it is enough that, for every `T` in `Q(P)`, the category of pairs of a
morphism `h : X ⟶ N` in `W` and a Q-morphism `kernel h ⟶ T` has a contractible classifying space.

* The pairs in which `kernel h ⟶ T` is given by a deflation `T ↠ kernel h` form a reflective
  subcategory. To reflect a pair, factor `kernel h ⟶ T` as an inflation `kernel h ↣ S` and a
  reversed deflation `S ↞ T`, and push out `X` along the inflation. This gives a morphism to `N`
  with kernel `S` and the same image as `h`.
* On this subcategory, the functor `(h, kernel h ⟶ T) ↦ image h` to the ordered set of the
  subobjects of `N` whose inclusion is in `W` has a left adjoint, which sends `J` to the inclusion
  `J ⟶ N` and the reversed deflation `0 ↞ T`.
* This ordered set has a greatest element, so its classifying space is contractible.

## Main results

* `TauCeti.ExactStructure.QConstruction.SpanOver.isStronglyCocartesian_homOfInflation`: the
  pushouts along inflations of kernels are strongly cocartesian for the kernel functor.
* `contractibleSpace_classifyingSpace_costructuredArrow_kernelFunctor`: the hypothesis of Theorem A.
* `TauCeti.ExactStructure.QConstruction.SpanOver.kernelFunctorHomotopyEquiv`: the homotopy
  equivalence for a general class `W`.
* `TauCeti.ExactStructure.QConstruction.SpanOver.kernelFunctorEpiHomotopyEquiv` and
  `TauCeti.ExactStructure.QConstruction.SpanOver.kernelFunctorIsoModSerreHomotopyEquiv`: the
  homotopy equivalences for epimorphisms and for isomorphisms modulo `P`.
* `TauCeti.ExactStructure.QConstruction.SpanOver.mapOfLEEpiHomotopyEquiv`: the inclusion of the
  epimorphisms in the isomorphisms modulo `P` is a homotopy equivalence.
* `TauCeti.ExactStructure.QConstruction.SpanOver.mapHomotopyEquiv`: composition with an isomorphism
  modulo `P` is a homotopy equivalence.

## References

* Daniel Quillen, *Higher algebraic K-theory: I*, in *Algebraic K-theory I*, Lecture Notes in
  Mathematics **341** (1973), 85--147, §5, proof of Theorem 5.
* Charles A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter V,
  Section 5, Claims 5.1.4, 5.1.5 and 5.1.6 in the proof of the Abelian Localization Theorem 5.1.
-/

public section

open CategoryTheory Limits TauCeti.CategoryTheory

universe v u

namespace TauCeti.ExactStructure.QConstruction.SpanOver

section Contractible

variable {A : Type u} [Category.{v} A] [Abelian A] {P : ObjectProperty A} [P.IsSerreClass]
  {W : MorphismProperty A} {N : A} (hW : W ≤ P.monoModSerre)

/-- Let `ι : X ↣ X'` be an inflation over `N` such that `X'` is the pushout of `X` along the induced
morphism `κ` of kernels. Then `ι` gives a strongly cocartesian morphism for the kernel functor. -/
theorem isStronglyCocartesian_homOfInflation {X X' : SpanOver (abelian A) W N}
    {ι : X.left ⟶ X'.left} (hι : (abelian A).IsInflation ι) (w : ι ≫ X'.hom = X.hom)
    {κ : kernel X.hom ⟶ kernel X'.hom} (sq : IsPushout (kernel.ι X.hom) κ ι (kernel.ι X'.hom)) :
    (kernelFunctor P hW).IsStronglyCocartesian
      ((kernelFunctor P hW).map (homOfInflation ι hι w)) (homOfInflation ι hι w) := by
  have hX := prop_kernel P hW X
  have hX' := prop_kernel P hW X'
  refine Functor.isStronglyCocartesian_map_iff.2 fun Z g f hf ↦ ?_
  have hZ := prop_kernel P hW Z
  obtain ⟨f, hfN⟩ := f
  obtain ⟨F, a, ha, b, hb, rfl⟩ := exists_ofInflation_comp_ofDeflation f
  obtain ⟨l, hal, hbl⟩ := isOver_ofInflation_comp_ofDeflation_iff.1 hfN
  have := (abelian_isDeflation_iff b).1 hb
  -- The kernel of `l : F ⟶ N` is a quotient of that of `Z`.
  have hl : P (kernel l) := P.prop_X₂_of_exact ((kernelCokernelCompSequence_exact b l).exact 1)
    (hbl ▸ hZ) (P.prop_of_isZero (isZero_cokernel_of_epi b))
  have hfk := kernelHom_ofInflation_comp_ofDeflation hX hZ ha hb hl hal hbl
  have hιk : (kernelFunctor P hW).map (homOfInflation ι hι w) = _ :=
    kernelHom_ofInflation hX hX' hι w
  rw [hιk] at hf
  obtain ⟨c, hc, hκc, hg⟩ := ofInflation_comp_eq_iff.1 (hf.symm.trans hfk)
  have := (abelian_isInflation_iff c).1 hc
  have hκ : κ = (kernelMap hX hX' ι (by simp [w])).hom :=
    (cancel_mono (kernel.ι X'.hom)).1 (by rw [← sq.w, kernelMap_hom_ι])
  -- Glue `a` and the inclusion of kernels `c` to a morphism `d : X' ⟶ F`.
  let d : X'.left ⟶ F := sq.desc a (c.hom ≫ kernel.ι l) (by
    simpa [hκ] using congr($(hκc).hom ≫ kernel.ι l).symm)
  have hιd : ι ≫ d = a := sq.inl_desc _ _ _
  have hkd : kernel.ι X'.hom ≫ d = c.hom ≫ kernel.ι l := sq.inr_desc _ _ _
  have hdl : d ≫ l = X'.hom := sq.hom_ext (by rw [reassoc_of% hιd, hal, w])
    (by rw [reassoc_of% hkd, kernel.condition, kernel.condition, comp_zero])
  have hd : Mono d := Preadditive.mono_of_cancel_zero _ fun t ht ↦ by
    have ht' : t ≫ X'.hom = 0 := by rw [← hdl, reassoc_of% ht, zero_comp]
    have h0 : kernel.lift _ t ht' ≫ c.hom ≫ kernel.ι l = 0 := by
      rw [← hkd, kernel.lift_ι_assoc, ht]
    have : Mono c.hom := inferInstanceAs (Mono (P.ι.map c))
    rw [← kernel.lift_ι _ t ht', zero_of_comp_mono (c.hom ≫ kernel.ι l) h0, zero_comp]
  have hd' := (abelian_isInflation_iff d).2 hd
  have hdc : kernelMap hX' hl d (by simp [hdl]) = c := hom_kernel_ext (by simp [hkd])
  refine ⟨⟨ofInflation d hd' ≫ ofDeflation b hb,
      isOver_ofInflation_comp_ofDeflation_iff.2 ⟨l, hdl, hbl⟩⟩,
    ⟨?_, hom_ext (ofInflation_comp_eq_iff.2 ⟨d, hd', hιd, rfl⟩)⟩, fun χ ⟨hχ, hχ'⟩ ↦ ?_⟩
  · refine (kernelHom_ofInflation_comp_ofDeflation hX' hZ hd' hb hl hdl hbl).trans ?_
    simpa only [hdc] using hg
  · obtain ⟨χ, hχN⟩ := χ
    obtain ⟨d', hd'', hιd', rfl⟩ := ofInflation_comp_eq_iff.1 (congrArg Hom.hom hχ')
    obtain ⟨l', hdl', hbl'⟩ := isOver_ofInflation_comp_ofDeflation_iff.1 hχN
    obtain rfl : l' = l := (cancel_epi b).1 (hbl'.trans hbl.symm)
    have H := ofInflation_comp_ofDeflation_left_inj.1 <|
      ((kernelHom_ofInflation_comp_ofDeflation hX' hZ hd'' hb hl hdl' hbl).symm.trans hχ).trans
        hg.symm
    have hkd' : kernel.ι X'.hom ≫ d' = c.hom ≫ kernel.ι l' := by simp [← H]
    obtain rfl : d' = d := sq.hom_ext (hιd'.trans hιd.symm) (hkd'.trans hkd.symm)
    rfl

/-- Let `h : X ⟶ N` be a morphism with a monomorphism `i : kernel h ⟶ S`. Pushing out `X` along `i`
gives a morphism with kernel `S` and the same image. -/
private theorem exists_isPushout_kernel {X S : A} (h : X ⟶ N) (i : kernel h ⟶ S) [Mono i] :
    ∃ (M : A) (h' : M ⟶ N) (ι : X ⟶ M) (_ : Mono ι) (e : S ≅ kernel h'), ι ≫ h' = h ∧
      imageSubobject h' = imageSubobject h ∧
        IsPushout (kernel.ι h) (i ≫ e.hom) ι (kernel.ι h') := by
  let E : ShortComplex A := .mk (kernel.ι h) (factorThruImage h)
    (comp_factorThruImage_eq_zero (kernel.condition h))
  have hE : E.ShortExact := (ShortComplex.exact_kernel h).shortExact_factorThruImage
  have sq : IsPushout E.f i _ _ := IsPushout.of_hasPushout (kernel.ι h) i
  have hS' := shortExact_cobaseChange hE sq
  obtain ⟨π, hπ, hπ₁, hπ₂, hk⟩ : ∃ (π : pushout (kernel.ι h) i ⟶ image h) (_ : Epi π),
      pushout.inl _ _ ≫ π = factorThruImage h ∧ ∃ w : pushout.inr (kernel.ι h) i ≫ π = 0,
        Nonempty (IsLimit (KernelFork.ofι _ w)) :=
    ⟨_, hS'.epi_g, inl_cobaseChangeπ E sq, inr_cobaseChangeπ E sq, ⟨hS'.fIsKernel⟩⟩
  obtain ⟨hk⟩ := hk
  let e := (isKernelCompMono hk (image.ι h) rfl).conePointUniqueUpToIso
    (kernelIsKernel (π ≫ image.ι h))
  have he : e.hom ≫ kernel.ι (π ≫ image.ι h) = pushout.inr _ _ :=
    IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero
  refine ⟨_, π ≫ image.ι h, pushout.inl _ _, inferInstance, e, ?_, ?_, ?_⟩
  · rw [reassoc_of% hπ₁, image.fac]
  · rw [imageSubobject_comp_eq_of_epi, ← imageSubobject_comp_eq_of_epi (factorThruImage h)]
    simp only [image.fac]
  · exact sq.of_iso (Iso.refl _) (Iso.refl _) e (Iso.refl _) (by simp [E]) (by simp) (by simp)
      (by simp [he])

/-- Suppose that whether a morphism to `N` with kernel in `P` belongs to `W` depends only on its
image. Then every Q-morphism `f` from the kernel of `X ⟶ N` to `T` factors as the image of a
strongly cocartesian morphism `X ⟶ X'`, which is an inflation on kernels, and the reversed
Q-morphism of a deflation from `T` to the kernel of `X'`. -/
theorem exists_isStronglyCocartesian_comp_eq
    (hW' : ∀ ⦃X Y : A⦄ (h : X ⟶ N) (k : Y ⟶ N), imageSubobject h = imageSubobject k →
      P.monoModSerre k → W h → W k)
    (X : SpanOver (abelian A) W N) {T : P.FullSubcategory}
    (f : (kernelFunctor P hW).obj X ⟶ QConstruction.mk (abelian P.FullSubcategory) T) :
    ∃ (X' : SpanOver (abelian A) W N) (φ : X ⟶ X')
      (r : (kernelFunctor P hW).obj X' ⟶ QConstruction.mk (abelian P.FullSubcategory) T),
      (kernelFunctor P hW).IsStronglyCocartesian ((kernelFunctor P hW).map φ) φ ∧
        inflations _ ((kernelFunctor P hW).map φ) ∧ deflations _ r ∧
          (kernelFunctor P hW).map φ ≫ r = f := by
  have hX := prop_kernel P hW X
  obtain ⟨S, i, hi, j, hj, rfl⟩ := exists_ofInflation_comp_ofDeflation
    (E := abelian P.FullSubcategory) (X := ⟨kernel X.hom, hX⟩) (Y := T) f
  have := (abelian_isInflation_iff i).1 hi
  have := (abelian_isDeflation_iff j).1 hj
  have : Mono i.hom := inferInstanceAs (Mono (P.ι.map i))
  obtain ⟨M, h, ι, _, e, hιh, him, sq⟩ := exists_isPushout_kernel X.hom i.hom
  have hM : P (kernel h) := P.prop_of_iso e S.property
  let X' : SpanOver (abelian A) W N := ⟨M, h, hW' X.hom h him.symm hM X.prop⟩
  let e' : S ≅ (⟨kernel h, hM⟩ : P.FullSubcategory) := P.isoMk e
  have hι := (abelian_isInflation_iff ι).2 ‹_›
  have hφ := kernelHom_ofInflation hX hM hι hιh
  have hie : kernelMap hX hM ι (by simp [hιh]) = i ≫ e'.hom :=
    hom_kernel_ext (by rw [kernelMap_hom_ι, ← sq.w.symm]; simp [e'])
  have hj' : Epi (j ≫ e'.hom) := epi_comp _ _
  have hφ' : inflations _ ((kernelFunctor P hW).map (homOfInflation (Y := X') ι hι hιh)) :=
    (inflations_iff (E := abelian P.FullSubcategory) (X := ⟨kernel X.hom, hX⟩)
      (Y := ⟨kernel h, hM⟩)).2 ⟨_, _, hφ.symm⟩
  refine ⟨X', homOfInflation (Y := X') ι hι hιh, ofDeflation (j ≫ e'.hom)
    ((abelian_isDeflation_iff _).2 hj'), isStronglyCocartesian_homOfInflation hW hι hιh sq,
    hφ', deflations_ofDeflation _ _, ?_⟩
  refine (congrArg (· ≫ _) hφ).trans (ofInflation_comp_ofDeflation_eq_iff.2 ⟨e'.symm, ?_, ?_⟩)
  · simp [hie]
  · simp

/-- If there is a Q-morphism over `N` from `X ⟶ N` to `Y ⟶ N`, then the image of the first is
contained in that of the second. -/
theorem imageSubobject_le_of_hom {X Y : SpanOver (abelian A) W N} (f : X ⟶ Y) :
    imageSubobject X.hom ≤ imageSubobject Y.hom := by
  obtain ⟨f, hf⟩ := f
  obtain ⟨M, p, hp, i, hi, rfl⟩ := homMk_surjective f
  have := (abelian_isDeflation_iff p).1 hp
  rw [← imageSubobject_comp_eq_of_epi p, isOver_homMk_iff.1 hf]
  exact imageSubobject_comp_le _ _

omit [P.IsSerreClass] in
/-- Let `L` be the preimage in `Y` of a subobject `J` of `N`. The kernel of `L ⟶ N` is that of
`Y ⟶ N`. -/
private theorem isIso_kernelMap_pullback {Y : A} {h : Y ⟶ N} (hY : P (kernel h)) (J : Subobject N)
    (hL : P (kernel (((Subobject.pullback h).obj J).arrow ≫ h))) :
    IsIso (kernelMap hL hY ((Subobject.pullback h).obj J).arrow (kernel.condition _)) := by
  have w : (0 : kernel h ⟶ J) ≫ J.arrow = kernel.ι h ≫ h := by simp
  let s : (⟨kernel h, hY⟩ : P.FullSubcategory) ⟶ ⟨_, hL⟩ :=
    P.homMk (kernel.lift _ ((Subobject.isPullback h J).lift 0 (kernel.ι h) w) (by simp))
  have : IsSplitEpi (kernelMap hL hY ((Subobject.pullback h).obj J).arrow (kernel.condition _)) :=
    ⟨⟨s, hom_kernel_ext (by simp [s])⟩⟩
  exact isIso_of_mono_of_isSplitEpi _

/-- A subobject `i : M ⟶ Y` which contains the kernel of `h : Y ⟶ N`, and which `h` maps onto the
subobject `J` of `N`, is the preimage of `J`. -/
private theorem mk_eq_pullback {M Y : A} {h : Y ⟶ N} {J : Subobject N} {p : M ⟶ J} [Epi p]
    {i : M ⟶ Y} [Mono i] (w : p ≫ J.arrow = i ≫ h) {r : kernel h ⟶ M} (hr : r ≫ i = kernel.ι h) :
    Subobject.mk i = (Subobject.pullback h).obj J := by
  have hJ : (Subobject.exists h).obj (Subobject.mk i) = J := by
    rw [Subobject.exists_mk_eq_imageSubobject, ← w, imageSubobject_comp_eq_of_epi,
      imageSubobject_mono, Subobject.mk_arrow]
  rw [← hJ, Subobject.pullback_exists_eq_self_of_kernelSubobject_le _
    (Subobject.mk_le_mk_of_comm r hr)]

/-- Let `J` be a subobject of `N` contained in the image of `Y ⟶ N`, and let `q` be a deflation from
`T` to the kernel of `Y ⟶ N`. There is a unique Q-morphism `J ⟶ Y` over `N` whose Q-morphism of
kernels composes with the reversed Q-morphism of `q` to that of the deflation `q₀` from `T` to the
kernel of `J ⟶ N`, which is zero. It is the span `J ↞ L ↣ Y`, for `L` the preimage of `J`. -/
theorem existsUnique_kernelFunctor_map_comp_eq {J : Subobject N} (hJ : W J.arrow)
    {Y : SpanOver (abelian A) W N} (hJY : J ≤ imageSubobject Y.hom) {T : P.FullSubcategory}
    {q : T ⟶ ⟨kernel Y.hom, prop_kernel P hW Y⟩} (hq : (abelian P.FullSubcategory).IsDeflation q)
    {q₀ : T ⟶ ⟨kernel J.arrow, prop_kernel P hW ⟨_, _, hJ⟩⟩}
    (hq₀ : (abelian P.FullSubcategory).IsDeflation q₀) :
    ∃! f : (⟨_, _, hJ⟩ : SpanOver (abelian A) W N) ⟶ Y,
      (kernelFunctor P hW).map f ≫ ofDeflation q hq = ofDeflation q₀ hq₀ := by
  have hY := prop_kernel P hW Y
  have hK : IsZero (kernel J.arrow) := isZero_kernel_of_mono _
  have := Subobject.epi_pullbackπ_of_le_imageSubobject Y.hom hJY
  have sq := Subobject.isPullback Y.hom J
  let p := Subobject.pullbackπ Y.hom J
  let i := ((Subobject.pullback Y.hom).obj J).arrow
  have hp : (abelian A).IsDeflation p := (abelian_isDeflation_iff p).2 inferInstance
  have hi : (abelian A).IsInflation i := (abelian_isInflation_iff i).2 inferInstance
  have hL : P (kernel (i ≫ Y.hom)) :=
    P.prop_of_mono (kernel.map _ Y.hom i (𝟙 N) (by simp)) hY
  have hiso := isIso_kernelMap_pullback hY J hL
  have key := kernelHom_homMk (prop_kernel P hW ⟨_, _, hJ⟩) hY hp hi hL sq.w rfl
  refine ⟨⟨homMk p hp i hi, isOver_homMk_iff.2 sq.w⟩, ?_, fun f hf ↦ hom_ext ?_⟩
  · let a := kernelMap hL (prop_kernel P hW ⟨_, _, hJ⟩) p (by rw [sq.w, kernel.condition])
    let b := kernelMap hL hY i (kernel.condition _)
    have ha : Epi a := epi_kernelMap hL _ p sq.w
    have hab : Epi (inv b ≫ a) := epi_comp _ _
    have H : ofDeflation (inv b ≫ a) ((abelian_isDeflation_iff _).2 hab) =
        homMk a ((abelian_isDeflation_iff _).2 ha) b
          ((abelian_isInflation_iff _).2 inferInstance) :=
      (homMk_id_right _ _ ((abelian _).isInflation_id _)).symm.trans
        (homMk_eq_homMk_iff.2 ⟨(asIso b).symm, by simp, by simp⟩)
    exact (congrArg (· ≫ _) key).trans (comp_ofDeflation_eq_ofDeflation_iff.2
      ⟨inv b ≫ a, _, ObjectProperty.hom_ext _ (hK.eq_of_tgt _ _), H⟩)
  · obtain ⟨f, hfN⟩ := f
    obtain ⟨M, p', hp', i', hi', rfl⟩ := homMk_surjective f
    have w := isOver_homMk_iff.1 hfN
    have := (abelian_isDeflation_iff p').1 hp'
    have := (abelian_isInflation_iff i').1 hi'
    have hM : P (kernel (i' ≫ Y.hom)) :=
      P.prop_of_mono (kernel.map _ Y.hom i' (𝟙 N) (by simp)) hY
    have := isIso_right_of_homMk_comp_ofDeflation_eq hq ((congrArg (· ≫ _)
      (kernelHom_homMk (prop_kernel P hW ⟨_, _, hJ⟩) hY hp' hi' hM w rfl)).symm.trans hf)
    have hL' := mk_eq_pullback w
      (r := (inv (kernelMap hM hY i' (kernel.condition _))).hom ≫ kernel.ι _) (by
        rw [Category.assoc, ← kernelMap_hom_ι hM hY i' (kernel.condition _)]
        simp)
    exact homMk_eq_homMk_iff.2 ⟨Subobject.isoOfMkEq i' _ hL',
      (cancel_mono J.arrow).1 (by rw [Category.assoc, sq.w, ← Category.assoc, w]; simp),
        by simp [i]⟩

variable (hW' : ∀ ⦃X Y : A⦄ (h : X ⟶ N) (k : Y ⟶ N), imageSubobject h = imageSubobject k →
  P.monoModSerre k → W h → W k)

/-- The pairs of a morphism `h : X ⟶ N` in `W` and a Q-morphism `kernel h ⟶ T` given by a deflation
`T ↠ kernel h`, as a full subcategory of the comma category of the kernel functor over `T`. -/
private abbrev DeflationOver (T : P.FullSubcategory) : Type _ :=
  ObjectProperty.FullSubcategory fun X : CostructuredArrow (kernelFunctor (N := N) P hW)
    (QConstruction.mk (abelian P.FullSubcategory) T) ↦ deflations _ X.hom

include hW' in
/-- The subcategory `DeflationOver` is reflective. -/
private theorem isRightAdjoint_ι_deflationOver (T : P.FullSubcategory) :
    (ObjectProperty.ι fun X : CostructuredArrow (kernelFunctor (N := N) P hW)
      (QConstruction.mk (abelian P.FullSubcategory) T) ↦ deflations _ X.hom).IsRightAdjoint :=
  Functor.isRightAdjoint_ι_costructuredArrow (L := inflations _)
    (fun X f ↦ exists_isStronglyCocartesian_comp_eq hW hW' X f)
    fun _ _ _ _ _ _ _ hl hr h ↦ existsUnique_lift_inflations_deflations hl hr h

/-- The subobjects of `N` whose inclusion lies in `W`. -/
private abbrev WSubobject (W : MorphismProperty A) (N : A) : Type _ :=
  ObjectProperty.FullSubcategory fun J : Subobject N ↦ W J.arrow

/-- The image in `N`, as a functor to the subobjects of `N` whose inclusion lies in `W`. -/
private noncomputable def imageFunctor (T : P.FullSubcategory) :
    DeflationOver (N := N) hW T ⥤ WSubobject W N where
  obj X := ⟨imageSubobject X.obj.left.hom, hW' X.obj.left.hom _ (by simp [imageSubobject_mono])
    (P.monoModSerre_of_mono _) X.obj.left.prop⟩
  map f := ObjectProperty.homMk (homOfLE (imageSubobject_le_of_hom f.hom.left))

/-- The functor `imageFunctor` has a left adjoint, which sends a subobject `J` to its inclusion,
with the reversed Q-morphism of the deflation from `T` to its zero kernel. -/
private theorem isRightAdjoint_imageFunctor (T : P.FullSubcategory) :
    (imageFunctor (N := N) hW hW' T).IsRightAdjoint := by
  refine isRightAdjoint_iff_hasInitial_structuredArrow.2 fun ⟨J, hJ⟩ ↦ ?_
  have hK : IsZero (kernel J.arrow) := isZero_kernel_of_mono _
  let q₀ : T ⟶ ⟨kernel J.arrow, prop_kernel P hW ⟨_, _, hJ⟩⟩ := 0
  have hq₀ : (abelian P.FullSubcategory).IsDeflation q₀ := (abelian_isDeflation_iff _).2
    ⟨fun _ _ _ ↦ ObjectProperty.hom_ext _ (hK.eq_of_src _ _)⟩
  let X : DeflationOver (N := N) hW T :=
    ⟨CostructuredArrow.mk (Y := (⟨_, _, hJ⟩ : SpanOver (abelian A) W N)) (ofDeflation q₀ hq₀),
      deflations_ofDeflation _ _⟩
  let I : StructuredArrow (⟨J, hJ⟩ : WSubobject W N) (imageFunctor (N := N) hW hW' T) :=
    StructuredArrow.mk (Y := X) (ObjectProperty.homMk (homOfLE
      ((imageSubobject_mono J.arrow).trans (Subobject.mk_arrow J)).ge))
  have (Z : StructuredArrow (⟨J, hJ⟩ : WSubobject W N) (imageFunctor (N := N) hW hW' T)) :
      Nonempty (Unique (I ⟶ Z)) := by
    obtain ⟨q, hq, hZ⟩ := (deflations_iff (E := abelian P.FullSubcategory) (Y := T)
      (X := ⟨_, prop_kernel P hW Z.right.obj.left⟩)).1 Z.right.property
    obtain ⟨f, hf, hf'⟩ := existsUnique_kernelFunctor_map_comp_eq hW hJ
      (leOfHom Z.hom.hom) hq hq₀
    refine ⟨⟨⟨StructuredArrow.homMk (ObjectProperty.homMk (CostructuredArrow.homMk f ?_))
      (ObjectProperty.hom_ext _ (Subsingleton.elim _ _))⟩, fun g ↦ ?_⟩⟩
    · exact (congrArg ((kernelFunctor P hW).map f ≫ ·) hZ.symm).trans hf
    · refine StructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _ (CostructuredArrow.hom_ext _ _
        (hf' _ ?_)))
      exact (congrArg ((kernelFunctor P hW).map g.right.hom.left ≫ ·) hZ).trans
        (CostructuredArrow.w g.right.hom)
  have (Z : StructuredArrow _ _) : Unique (I ⟶ Z) := (this Z).some
  exact hasInitial_of_unique I

include hW' in
/-- **The hypothesis of Theorem A for the kernel functor.** Suppose that `W` contains the identity
of `N`, and that whether a morphism to `N` with kernel in `P` belongs to `W` depends only on its
image. Then the category of the morphisms `X ⟶ N` in `W` with a Q-morphism from the kernel to `T`
has a contractible classifying space. -/
theorem contractibleSpace_classifyingSpace_costructuredArrow_kernelFunctor (hN : W (𝟙 N))
    (T : (abelian P.FullSubcategory).QConstruction) :
    ContractibleSpace (classifyingSpace (CostructuredArrow (kernelFunctor (N := N) P hW) T)) := by
  obtain ⟨T, rfl⟩ := mk_surjective _ T
  have hT : IsTerminal (⟨⊤, hW' (𝟙 N) _ (by simp [imageSubobject_mono, Subobject.top_eq_id])
      (P.monoModSerre_of_mono _) hN⟩ : WSubobject W N) :=
    IsTerminal.ofUniqueHom (fun J ↦ ObjectProperty.homMk (homOfLE le_top))
      fun _ _ ↦ ObjectProperty.hom_ext _ (Subsingleton.elim _ _)
  have := hT.contractibleSpace_classifyingSpace
  have := isRightAdjoint_imageFunctor (N := N) hW hW' T
  have := (Adjunction.ofIsRightAdjoint
    (imageFunctor (N := N) hW hW' T)).classifyingSpaceHomotopyEquiv.symm.contractibleSpace
  have := isRightAdjoint_ι_deflationOver (N := N) hW hW' T
  exact (Adjunction.ofIsRightAdjoint (ObjectProperty.ι fun X : CostructuredArrow
    (kernelFunctor (N := N) P hW) (QConstruction.mk (abelian P.FullSubcategory) T) ↦
      deflations _ X.hom)).classifyingSpaceHomotopyEquiv.contractibleSpace

end Contractible

section HomotopyEquiv

-- Theorem A is stated for categories whose objects lie in `Type (max u v)`.
variable {A : Type (max u v)} [Category.{v} A] [Abelian A] (P : ObjectProperty A) [P.IsSerreClass]
  {W : MorphismProperty A} {N N' : A}

/-- **The kernel functor is a homotopy equivalence.** Let `W` be a class of morphisms with kernels
in the Serre class `P`, such that `W` contains the identity of `N` and membership in `W` of a
morphism to `N` with kernel in `P` depends only on its image. Then the kernel functor from the
category of morphisms to `N` in `W` to `Q(P)` induces a homotopy equivalence of classifying
spaces. -/
noncomputable def kernelFunctorHomotopyEquiv (hW : W ≤ P.monoModSerre)
    (hW' : ∀ ⦃X Y : A⦄ (h : X ⟶ N) (k : Y ⟶ N), imageSubobject h = imageSubobject k →
      P.monoModSerre k → W h → W k) (hN : W (𝟙 N)) :
    ContinuousMap.HomotopyEquiv (classifyingSpace (SpanOver (abelian A) W N))
      (classifyingSpace (abelian P.FullSubcategory).QConstruction) :=
  Functor.classifyingSpaceHomotopyEquivOfCostructuredArrow.{max u v, u} (kernelFunctor P hW)
    (contractibleSpace_classifyingSpace_costructuredArrow_kernelFunctor hW hW' hN)

/-- The homotopy equivalence `kernelFunctorHomotopyEquiv` is the map induced by the kernel
functor. -/
@[simp]
theorem kernelFunctorHomotopyEquiv_toFun (hW : W ≤ P.monoModSerre)
    (hW' : ∀ ⦃X Y : A⦄ (h : X ⟶ N) (k : Y ⟶ N), imageSubobject h = imageSubobject k →
      P.monoModSerre k → W h → W k) (hN : W (𝟙 N)) :
    (kernelFunctorHomotopyEquiv P hW hW' hN).toFun =
      (kernelFunctor P hW).classifyingSpaceMap.hom :=
  Functor.classifyingSpaceHomotopyEquivOfCostructuredArrow_toFun.{max u v, u} _ _

variable (N)

/-- The kernel functor on the category of isomorphisms modulo `P` with target `N` induces a homotopy
equivalence of classifying spaces. -/
noncomputable def kernelFunctorIsoModSerreHomotopyEquiv :
    ContinuousMap.HomotopyEquiv (classifyingSpace (SpanOver (abelian A) P.isoModSerre N))
      (classifyingSpace (abelian P.FullSubcategory).QConstruction) :=
  kernelFunctorHomotopyEquiv P P.isoModSerre_le_monoModSerre
    (fun _ _ _ _ e hk hh ↦ ⟨hk, (P.epiModSerre_iff_of_imageSubobject_eq e).1 hh.2⟩)
    (P.isoModSerre_of_isIso _)

/-- The homotopy equivalence `kernelFunctorIsoModSerreHomotopyEquiv` is the map induced by the
kernel functor. -/
@[simp]
theorem kernelFunctorIsoModSerreHomotopyEquiv_toFun :
    (kernelFunctorIsoModSerreHomotopyEquiv P N).toFun =
      (kernelFunctor (N := N) P P.isoModSerre_le_monoModSerre).classifyingSpaceMap.hom :=
  kernelFunctorHomotopyEquiv_toFun P _ _ _

/-- **Epimorphic kernel equivalence.** The kernel functor on the category of epimorphisms onto `N`
with kernel in `P` induces a homotopy equivalence of classifying spaces. -/
noncomputable def kernelFunctorEpiHomotopyEquiv :
    ContinuousMap.HomotopyEquiv
      (classifyingSpace (SpanOver (abelian A) (P.isoModSerre ⊓ .epimorphisms A) N))
      (classifyingSpace (abelian P.FullSubcategory).QConstruction) :=
  kernelFunctorHomotopyEquiv P (inf_le_left.trans P.isoModSerre_le_monoModSerre)
    (fun _ _ h k e hk hh ↦ by
      have : Epi k := (imageSubobject_eq_top_iff_epi k).1
        (e.symm.trans ((imageSubobject_eq_top_iff_epi h).2 hh.2))
      exact ⟨P.isoModSerre_of_epi k hk, this⟩)
    ⟨P.isoModSerre_of_isIso _, .infer_property _⟩

/-- The homotopy equivalence `kernelFunctorEpiHomotopyEquiv` is the map induced by the kernel
functor. -/
@[simp]
theorem kernelFunctorEpiHomotopyEquiv_toFun :
    (kernelFunctorEpiHomotopyEquiv P N).toFun = (kernelFunctor (N := N) P
      ((inf_le_left (b := .epimorphisms A)).trans
        P.isoModSerre_le_monoModSerre)).classifyingSpaceMap.hom :=
  kernelFunctorHomotopyEquiv_toFun P _ _ _

/-- **Epimorphic models suffice.** The inclusion of the category of epimorphisms onto `N` with
kernel in `P` in that of all isomorphisms modulo `P` with target `N` induces a homotopy equivalence
of classifying spaces. -/
noncomputable def mapOfLEEpiHomotopyEquiv :
    ContinuousMap.HomotopyEquiv
      (classifyingSpace (SpanOver (abelian A) (P.isoModSerre ⊓ .epimorphisms A) N))
      (classifyingSpace (SpanOver (abelian A) P.isoModSerre N)) :=
  (mapOfLE inf_le_left).classifyingSpaceHomotopyEquivOfZigzag
    (kernelFunctorEpiHomotopyEquiv_toFun P N) (kernelFunctorIsoModSerreHomotopyEquiv_toFun P N)
    (by rw [mapOfLE_comp_kernelFunctor])

/-- The homotopy equivalence `mapOfLEEpiHomotopyEquiv` is the map induced by the inclusion. -/
@[simp]
theorem mapOfLEEpiHomotopyEquiv_toFun :
    (mapOfLEEpiHomotopyEquiv P N).toFun =
      (mapOfLE (E := abelian A) (N := N) (W := P.isoModSerre ⊓ .epimorphisms A)
        (W' := P.isoModSerre) inf_le_left).classifyingSpaceMap.hom :=
  Functor.classifyingSpaceHomotopyEquivOfZigzag_toFun _ _ _ _

variable {N}

/-- Composition with an isomorphism `g : N ⟶ N'` modulo `P` induces a homotopy equivalence between
the classifying spaces of the categories of isomorphisms modulo `P` with target `N` and `N'`. -/
noncomputable def mapHomotopyEquiv (g : N ⟶ N') (hg : P.isoModSerre g) :
    ContinuousMap.HomotopyEquiv (classifyingSpace (SpanOver (abelian A) P.isoModSerre N))
      (classifyingSpace (SpanOver (abelian A) P.isoModSerre N')) :=
  (map g fun _ h hh ↦ P.isoModSerre.comp_mem h g hh hg).classifyingSpaceHomotopyEquivOfZigzag
    (kernelFunctorIsoModSerreHomotopyEquiv_toFun P N)
    (kernelFunctorIsoModSerreHomotopyEquiv_toFun P N')
    (.of_inv (kernelFunctorToMap P _ _ g _))

/-- The homotopy equivalence `mapHomotopyEquiv` is the map induced by composition with `g`. -/
@[simp]
theorem mapHomotopyEquiv_toFun (g : N ⟶ N') (hg : P.isoModSerre g) :
    (mapHomotopyEquiv P g hg).toFun =
      (map (E := abelian A) (W := P.isoModSerre) (W' := P.isoModSerre) g
        fun _ h hh ↦ P.isoModSerre.comp_mem h g hh hg).classifyingSpaceMap.hom :=
  Functor.classifyingSpaceHomotopyEquivOfZigzag_toFun _ _ _ _

/-- The homotopy equivalence `mapHomotopyEquiv` is compatible with those of the kernel functors, up
to the homotopy given by the inflations `kernel h ↣ kernel (h ≫ g)`. -/
theorem kernelFunctorIsoModSerreHomotopyEquiv_comp_mapHomotopyEquiv_homotopic (g : N ⟶ N')
    (hg : P.isoModSerre g) :
    ((kernelFunctorIsoModSerreHomotopyEquiv P N').toFun.comp
      (mapHomotopyEquiv P g hg).toFun).Homotopic
        (kernelFunctorIsoModSerreHomotopyEquiv P N).toFun := by
  rw [mapHomotopyEquiv_toFun, kernelFunctorIsoModSerreHomotopyEquiv_toFun,
    kernelFunctorIsoModSerreHomotopyEquiv_toFun, ← TopCat.hom_comp,
    ← Functor.classifyingSpaceMap_comp]
  exact Functor.classifyingSpaceMap_homotopic_of_zigzag (.of_inv (kernelFunctorToMap P _ _ g _))

end HomotopyEquiv

end TauCeti.ExactStructure.QConstruction.SpanOver
