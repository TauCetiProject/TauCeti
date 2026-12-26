/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.Ring.LocallyConstant
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.IdealFamily.Basic
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Zariski.Excision

import TauCeti.Algebra.Category.Grp.Preadditive

/-!
# Constant functions on closed loci

Let `ι : C ⥤ CommRingCat` and let `I` be a family of ideals for `ι`. Write `LC` for the functor of
locally constant `ZMod n`-valued functions on the spectra of the rings `ι c` (with `ZMod n` lifted
to an arbitrary universe, so that the values need not live in the universe of the rings),
`LC_{I=0}` for its quotient `I.zerosCoeff LC` by the sections that die on every object where `I` is
zero, and `O` for the locus `I.topLocus` where `I` is the unit ideal. We construct the morphism
`(ℤ[pt] / ℤ[O]) / n ⟶ LC_{I=0}` sending the generator to the constant function `1`, and prove
that, under a hypothesis on `I` relating the objects where `I` is zero to the maximal ideals
containing `I` (see below), after restriction along any functor it is an `Ext`-equivalence for
every coefficient functor with Zariski descent.

## Main definitions

* `CategoryTheory.IdealFamily.constToZeros`: the morphism `(ℤ[pt] / ℤ[O]) / n ⟶ LC_{I=0}` induced
  by `CategoryTheory.Functor.oneLocallyConstant : ℤ[pt] ⟶ LC`, computed by
  `CategoryTheory.IdealFamily.π_π_constToZeros`.

## Main results

* `CategoryTheory.IdealFamily.isExtEquivFor_whiskerLeft_constToZeros`: if, for each `c` and each
  maximal ideal `m ⊇ I.ideal c`, either some morphism from `c` to an object where `I` is zero has
  nonzero target ring, or `I` becomes the unit ideal along every morphism inverting some `a ∉ m`,
  then for every functor `φ : C' ⥤ C` and every coefficient functor `F` on
  `C'` with Zariski descent for the rings `ι (φ c')`, the restriction of `I.constToZeros n` along
  `φ` induces bijections on `Ext(-, F)` in every degree.

The hypothesis on `I` holds, for instance, whenever every maximal ideal `m ⊇ I.ideal c` admits a
morphism `c ⟶ d` to an object with `ι d` nonzero and `I.ideal d = ⊥`, such as the quotient of
`ι c` by `m` when the category is closed under such quotients.

## References

* J. S. Milne, *Étale Cohomology*, Princeton University Press, 1980, Chapter VI.
* Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
  `src/Lib/Cohomology/TorsionTheories.lean` (`New.Variety.IdealFamily.constToZeros`,
  `New.Variety.IdealFamily.isCohomEquiv_constToZeros`, `New.Variety.exists_locConst_eq_const`,
  `New.Variety.Theory.isZariskiLocallyTop_ker_toZerosCoeff`).
  The source works over tests over an aic local ring with a prime `ℓ` and assumes a theory whose
  coefficient is `LC`; here `ι` is arbitrary, `n` is any natural number, and the only property of
  the theory that the proof uses is replaced by the hypothesis on `I` above.
-/

public section

open CategoryTheory Limits

universe t w r v u v' u'

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] {ι : C ⥤ CommRingCat.{r}} (n : ℕ)

namespace IdealFamily

variable (I : IdealFamily ι)

/-- The morphism `(ℤ[pt] / ℤ[O]) / n ⟶ LC_{I=0}`, where `O = I.topLocus` is the locus where `I` is
the unit ideal and `LC_{I=0} = I.zerosCoeff LC` is the quotient of the locally constant
`ZMod n`-valued functions (with `ZMod n` lifted to the universe `w`) by the sections that die where
`I` is zero, sending the generator to the constant function `1`. -/
noncomputable def constToZeros :
    cokernel (n • 𝟙 (cokernel
        (Functor.whiskerRight (I.topLocus.{max r w}).ι AddCommGrpCat.free))) ⟶
      I.zerosCoeff (ι ⋙ CommRingCat.locallyConstantSpec (ULift.{w} (ZMod n))) :=
  cokernel.desc _ (cokernel.desc _ (ι.oneLocallyConstant n ≫ I.toZerosCoeff _)
    (AddCommGrpCat.free_natTrans_ext fun c x ↦ by
      simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, NatTrans.app_zero,
        AddCommGrpCat.zero_apply]
      -- the spectrum of a zero ring is empty, so it carries only one locally constant function
      refine (I.subsingleton_zerosCoeff_of_eq_top (fun _ h ↦ ?_)
        ((I.mem_topLocus_iff _).1 x.property)).elim _ _
      have := PrimeSpectrum.isEmpty_iff_subsingleton.2 h
      exact ⟨fun _ _ ↦ LocallyConstant.ext fun P ↦ isEmptyElim P⟩)) <| by
    rw [Preadditive.nsmul_comp, Category.id_comp]
    ext c x
    simp only [NatTrans.app_nsmul, AddCommGrpCat.hom_nsmul, smul_apply,
      NatTrans.app_zero, AddCommGrpCat.hom_zero, zero_apply]
    have hn (s : LocallyConstant (PrimeSpectrum (ι.obj c)) (ULift.{w} (ZMod n))) : n • s = 0 :=
      LocallyConstant.ext fun P ↦ by simp
    exact I.nsmul_zerosCoeff_eq_zero _ n c hn _

/-- `I.constToZeros n` sends the class of the generator to the class of the constant function `1`:
its composite with the two cokernel projections is
`ι.oneLocallyConstant n ≫ I.toZerosCoeff _`. -/
@[reassoc (attr := simp)]
theorem π_π_constToZeros :
    cokernel.π (Functor.whiskerRight (I.topLocus.{max r w}).ι AddCommGrpCat.free) ≫
      cokernel.π (n • 𝟙 (cokernel
          (Functor.whiskerRight (I.topLocus.{max r w}).ι AddCommGrpCat.free))) ≫
        I.constToZeros n = ι.oneLocallyConstant n ≫ I.toZerosCoeff _ := by
  simp only [constToZeros, cokernel.π_desc]

/-- The class of `k` times the generator in `(ℤ[pt] / ℤ[O]) / n` at the object `c`. -/
private noncomputable def gen (c : C) (k : ℤ) :
    (cokernel (n • 𝟙 (cokernel (Functor.whiskerRight (I.topLocus.{w}).ι
      AddCommGrpCat.free)))).obj c :=
  (cokernel.π (n • 𝟙 (cokernel (Functor.whiskerRight (I.topLocus.{w}).ι AddCommGrpCat.free)))).app c
    ((cokernel.π (Functor.whiskerRight (I.topLocus.{w}).ι AddCommGrpCat.free)).app c
      (k • AddCommGrpCat.freeMk PUnit.unit))

/-- Every section of `(ℤ[pt] / ℤ[O]) / n` is the class of a multiple of the generator. -/
private lemma exists_gen {c : C}
    (x : (cokernel (n • 𝟙 (cokernel (Functor.whiskerRight (I.topLocus.{w}).ι
      AddCommGrpCat.free)))).obj c) : ∃ k : ℤ, I.gen.{w} n c k = x := by
  obtain ⟨y, rfl⟩ := (AddCommGrpCat.epi_iff_surjective ((cokernel.π (n • 𝟙 (cokernel
    (Functor.whiskerRight (I.topLocus.{w}).ι AddCommGrpCat.free)))).app c)).1 inferInstance x
  obtain ⟨z, rfl⟩ := (AddCommGrpCat.epi_iff_surjective ((cokernel.π
    (Functor.whiskerRight (I.topLocus.{w}).ι AddCommGrpCat.free)).app c)).1 inferInstance y
  obtain ⟨k, rfl⟩ : ∃ k : ℤ, k • FreeAddCommGroup.of PUnit.unit = z :=
    ⟨_, (FreeAddCommGroup.uniqueEquiv PUnit).symm_apply_apply z⟩
  -- the two sides differ only in how the type of `k • FreeAddCommGroup.of PUnit.unit` is written
  -- (`FreeAddCommGroup PUnit` or `((Functor.const C).obj PUnit ⋙ AddCommGrpCat.free).obj c`),
  -- which agree by definition
  exact ⟨k, by rw [gen, AddCommGrpCat.freeMk_eq_of]; rfl⟩

/-- Pushing the class of `k` times the generator along a morphism gives the class of `k` times the
generator. -/
private lemma map_gen {c d : C} (f : c ⟶ d) (k : ℤ) :
    (cokernel (n • 𝟙 (cokernel (Functor.whiskerRight (I.topLocus.{w}).ι
      AddCommGrpCat.free)))).map f (I.gen.{w} n c k) = I.gen n d k := by
  simp only [gen, map_zsmul]
  rw [← NatTrans.naturality_apply, I.topLocus.cokernel_map_cokernel_π_freeMk]
  -- the sides differ only by `((Functor.const C).obj PUnit).map f PUnit.unit`, which is
  -- `PUnit.unit` by definition
  rfl

/-- The class of `k` times the generator vanishes on an object where `I` is the unit ideal. -/
private lemma gen_eq_zero_of_eq_top {d : C} (hd : I.ideal d = ⊤) (k : ℤ) :
    I.gen.{w} n d k = 0 := by
  rw [gen, map_zsmul,
    I.topLocus.cokernel_π_free_app_freeMk_of_mem (y := PUnit.unit) ((I.mem_topLocus_iff _).2 hd),
    zsmul_zero, map_zero]

/-- The class of `k` times the generator vanishes when `n` divides `k`. -/
private lemma gen_eq_zero_of_intCast_eq_zero {d : C} {k : ℤ} (hk : (k : ZMod n) = 0) :
    I.gen.{w} n d k = 0 := by
  obtain ⟨r, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd k n).1 hk
  rw [gen, mul_smul, natCast_zsmul, map_nsmul]
  simpa [NatTrans.app_nsmul] using NatTrans.app_apply_eq_zero_of_comp_eq_zero
    (cokernel.condition (n • 𝟙 (cokernel (Functor.whiskerRight (I.topLocus.{w}).ι
      AddCommGrpCat.free)))) d _

/-- `I.constToZeros n` sends the class of `k` times the generator to the class of the constant
function `k`. -/
private lemma constToZeros_app_gen (c : C) (k : ℤ) :
    (constToZeros.{w} n I).app c (I.gen n c k) =
      (I.toZerosCoeff _).app c
        (LocallyConstant.const (PrimeSpectrum (ι.obj c)) (k : ULift.{w} (ZMod n))) := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (I.π_π_constToZeros n) c)
    (k • AddCommGrpCat.freeMk PUnit.unit)
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
  rw [gen, h, map_zsmul, Functor.oneLocallyConstant_app_freeMk]
  congr 1
  -- `simp` does not evaluate `k • f` pointwise here (no `IsSMulApply ℤ` instance is found for
  -- `LocallyConstant _ (ULift (ZMod n))`); the action is pointwise by definition
  exact LocallyConstant.ext fun _ ↦ zsmul_one k

/-- The kernel of `I.constToZeros n` is Zariski-locally zero. A section is the class of `k` times
the generator, and it lies in the kernel when the constant function `k` dies where `I` is zero. If
`n ∣ k` the class is zero. Otherwise near a maximal ideal not containing `I`, and, by `hI`, near one
containing `I`, the ideal `I` becomes the unit ideal, which kills the class. -/
private lemma exists_map_eq_zero_of_constToZeros_app_eq_zero
    (hI : ∀ (c : C) (m : Ideal (ι.obj c)), m.IsMaximal → I.ideal c ≤ m →
      (∀ (d : C) (_ : c ⟶ d), I.ideal d = ⊥ → Subsingleton (ι.obj d)) →
      ∃ a ∉ m, ∀ (d : C) (f : c ⟶ d), IsUnit (ι.map f a) → I.ideal d = ⊤)
    {c : C} (x : (cokernel (n • 𝟙 (cokernel (Functor.whiskerRight (I.topLocus.{max r w}).ι
      AddCommGrpCat.free)))).obj c) (hx : (constToZeros.{w} n I).app c x = 0)
    (m : Ideal (ι.obj c)) (hm : m.IsMaximal) :
    ∃ a ∉ m, ∀ (d : C) (f : c ⟶ d), IsUnit (ι.map f a) →
      (cokernel (n • 𝟙 (cokernel (Functor.whiskerRight (I.topLocus.{max r w}).ι
        AddCommGrpCat.free)))).map f x = 0 := by
  obtain ⟨k, rfl⟩ := I.exists_gen n x
  rw [constToZeros_app_gen, toZerosCoeff_app_eq_zero_iff] at hx
  by_cases hk : (k : ZMod n) = 0
  · refine ⟨1, (Ideal.ne_top_iff_one m).1 hm.ne_top, fun d f _ ↦ ?_⟩
    rw [map_gen, I.gen_eq_zero_of_intCast_eq_zero n hk]
  have hsub (d : C) (f : c ⟶ d) (hd : I.ideal d = ⊥) : Subsingleton (ι.obj d) :=
    PrimeSpectrum.isEmpty_iff_subsingleton.1 ⟨fun P ↦ hk <| by
      simpa using congrArg
        (fun s : LocallyConstant (PrimeSpectrum (ι.obj d)) (ULift.{w} (ZMod n)) ↦ (s P).down)
        (hx d f hd)⟩
  obtain ⟨a, ha, h⟩ := I.exists_notMem_map_eq_zero_or_eq_top _ (x := I.gen n c k) m fun hIm ↦ by
    obtain ⟨a, ha, h⟩ := hI c m hm hIm hsub
    exact ⟨a, ha, fun d f hf ↦ by rw [map_gen, I.gen_eq_zero_of_eq_top n (h d f hf)]⟩
  exact ⟨a, ha, fun d f hf ↦ (h d f hf).elim id fun htop ↦ by
    rw [map_gen, I.gen_eq_zero_of_eq_top n htop]⟩

/-- The cokernel of `I.constToZeros n` is Zariski-locally zero: a locally constant function is
constant near every prime, and the class of a constant function lies in the range. -/
private lemma exists_map_mem_range_constToZeros_app {c : C}
    (y : (I.zerosCoeff (ι ⋙ CommRingCat.locallyConstantSpec (ULift.{w} (ZMod n)))).obj c)
    (m : Ideal (ι.obj c)) (hm : m.IsMaximal) :
    ∃ a ∉ m, ∀ (d : C) (f : c ⟶ d), IsUnit (ι.map f a) →
      (I.zerosCoeff _).map f y ∈ Set.range ((I.constToZeros n).app d) := by
  obtain ⟨s, rfl⟩ := I.toZerosCoeff_app_surjective _ c y
  let s' : LocallyConstant (PrimeSpectrum (ι.obj c)) (ULift.{w} (ZMod n)) := s
  obtain ⟨_, ⟨a, rfl⟩, haP, hsub⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.1
    (s'.isLocallyConstant {s' ⟨m, hm.isPrime⟩}) ⟨m, hm.isPrime⟩ rfl
  obtain ⟨k, hk⟩ : ∃ k : ℤ, (k : ULift.{w} (ZMod n)) = s' ⟨m, hm.isPrime⟩ :=
    (ZMod.intCast_surjective (s' ⟨m, hm.isPrime⟩).down).imp fun _ h ↦ ULift.ext h
  refine ⟨a, haP, fun d f hf ↦ ⟨I.gen n d k, ?_⟩⟩
  rw [constToZeros_app_gen, ← NatTrans.naturality_apply]
  congr 1
  refine LocallyConstant.ext fun Q ↦ ?_
  have hQ : PrimeSpectrum.comap (ι.map f).hom Q ∈ (PrimeSpectrum.basicOpen a : Set _) :=
    fun h ↦ Q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h hf)
  simpa [hk] using (hsub hQ).symm

end IdealFamily

section Equivalence

variable {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
  {ι : C ⥤ CommRingCat.{r}} (I : IdealFamily ι) (n : ℕ)

/-- **Closed loci.** Let `I` be a family of ideals for `ι : C ⥤ CommRingCat` such that, for every
maximal ideal `m ⊇ I.ideal c`, if every morphism from `c` to an object where `I` is zero lands in a
zero ring, then `I` becomes the unit ideal along every morphism inverting some `a ∉ m`. Then for
every functor `φ : C' ⥤ C` and every coefficient functor `F` on `C'` with Zariski descent for the
rings `ι (φ c')`, the restriction along `φ` of the morphism `(ℤ[pt] / ℤ[O]) / n ⟶ LC_{I=0}`
sending the generator to the constant function `1` induces bijections on `Ext(-, F)` in every
degree. The universe `r` of the rings is independent of the sizes of `C` and `C'`, so the theorem
applies to `φ = 𝟭 _` on a large category of algebras over a ring. -/
theorem IdealFamily.isExtEquivFor_whiskerLeft_constToZeros
    (hI : ∀ (c : C) (m : Ideal (ι.obj c)), m.IsMaximal → I.ideal c ≤ m →
      (∀ (d : C) (_ : c ⟶ d), I.ideal d = ⊥ → Subsingleton (ι.obj d)) →
      ∃ a ∉ m, ∀ (d : C) (f : c ⟶ d), IsUnit (ι.map f a) → I.ideal d = ⊤)
    (φ : C' ⥤ C) [HasExt.{t} (C' ⥤ AddCommGrpCat.{max r u' v' w})]
    {F : C' ⥤ AddCommGrpCat.{max r u' v' w}} (hF : HasZariskiDescent.{t} (φ ⋙ ι) F) :
    IsExtEquivFor.{t} F (Functor.whiskerLeft φ (constToZeros.{max u' v' w} n I)) :=
  isExtEquivFor_of_isZariskiLocallyZero.{t, max r w} (φ ⋙ ι) hF _
    (isZariskiLocallyZero_kernel_of_app_eq_zero _ _ fun c x hx m hm ↦ by
      obtain ⟨a, ha, h⟩ :=
        I.exists_map_eq_zero_of_constToZeros_app_eq_zero n hI (c := φ.obj c) x hx m hm
      exact ⟨a, ha, fun d f hf ↦ h _ (φ.map f) hf⟩)
    (isZariskiLocallyZero_cokernel_of_mem_range _ _ fun c y m hm ↦ by
      obtain ⟨a, ha, h⟩ := I.exists_map_mem_range_constToZeros_app n (c := φ.obj c) y m hm
      exact ⟨a, ha, fun d f hf ↦ h _ (φ.map f) hf⟩)

end Equivalence

end CategoryTheory
