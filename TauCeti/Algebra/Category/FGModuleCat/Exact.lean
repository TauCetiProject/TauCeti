/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import TauCeti.Algebra.Category.FGModuleCat.Basic
public import TauCeti.Algebra.Category.FGModuleCat.Zero
public import TauCeti.CategoryTheory.Exact.ExtensionClosed
public import TauCeti.CategoryTheory.Exact.Abelian

/-!
# Finitely generated modules are extension closed

Over any ring `R`, the middle term of a short exact sequence of `R`-modules with finitely
generated ends is finitely generated. Equivalently, `ModuleCat.isFG R` is closed under extensions
for the canonical exact structure of the abelian category `ModuleCat R`, which gives the instance
of Mathlib's `CategoryTheory.ObjectProperty.IsClosedUnderExtensions` for `ModuleCat.isFG R`.

## Main statements

* `TauCeti.isExtensionClosed_finiteModules`: `ModuleCat.isFG R` is extension closed.
* `TauCeti.shortExact_map_isFG_ι_iff`: over any ring, a short complex of
  finitely generated modules is short exact if and only if its image in all modules is.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits

universe u v

variable (R : Type u) [Ring R]

/-- **The finitely generated modules are extension closed**: the middle term of a short exact
sequence with finitely generated ends is finitely generated. -/
theorem isExtensionClosed_finiteModules :
    (ExactStructure.abelian (ModuleCat.{v} R)).IsExtensionClosed (ModuleCat.isFG R) where
  prop_X₂ {S} hS h₁ h₃ := by
    rw [ExactStructure.abelian_conflation] at hS
    have : Module.Finite R S.X₁ := (ModuleCat.isFG_iff S.X₁).mp h₁
    have : Module.Finite R S.X₃ := (ModuleCat.isFG_iff S.X₃).mp h₃
    exact (ModuleCat.isFG_iff S.X₂).mpr <|
      Module.Finite.of_exact (f := S.f.hom) (g := S.g.hom)
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).1 hS.exact)
      hS.moduleCat_surjective_g

instance : (ModuleCat.isFG.{v} R).IsClosedUnderExtensions :=
  (ExactStructure.isExtensionClosed_abelian_iff _).1 (isExtensionClosed_finiteModules R)

/-- In `FGModuleCat`, an epimorphism is surjective on elements: the cokernel of `e`,
the quotient of the codomain by the range of `e` — a finitely generated module, since
it is a quotient of one — detects any element outside the range. -/
private lemma surjective_of_epi {X Y : FGModuleCat.{v} R} {e : X ⟶ Y}
    (he : Epi e) : Function.Surjective e := by
  intro y
  let p : Submodule R ↥Y := LinearMap.range e.hom.hom
  let q : Y ⟶ FGModuleCat.of R (↥Y ⧸ p) := FGModuleCat.ofHom p.mkQ
  have hq0 : e ≫ q = 0 := by
    ext x
    change p.mkQ (e x) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact LinearMap.mem_range_self _ _
  have hq : q = 0 := (cancel_epi e).mp (by rw [hq0, comp_zero])
  have hy : q y = 0 := by rw [hq]; rfl
  have hmem : y ∈ p := by
    have h2 : p.mkQ y = 0 := hy
    rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h2
  obtain ⟨x, hx⟩ := hmem
  exact ⟨x, hx⟩

/-- The left homology data of a complex of finitely generated modules whose image in
all modules is short exact: the cycles are the range of `f` (a finitely generated
module, as a quotient of the source), the homology is zero, and the kernel universal
property is supplied by the identification of the range of `f` with the kernel of `g`
in all modules. -/
private def leftHomologyData_of_map_shortExact
    {C : ShortComplex (FGModuleCat.{v} R)}
    (h : (C.map (ModuleCat.isFG R).ι).ShortExact) : C.LeftHomologyData := by
  have hrk : LinearMap.range C.f.hom.hom = LinearMap.ker C.g.hom.hom :=
    h.exact.moduleCat_range_eq_ker
  let K : FGModuleCat.{v} R := FGModuleCat.of R (↥(LinearMap.range C.f.hom.hom))
  let iK : K ⟶ C.X₂ := FGModuleCat.ofHom (LinearMap.range C.f.hom.hom).subtype
  have : Mono iK :=
    ConcreteCategory.mono_of_injective iK (fun a b hab => Subtype.ext hab)
  have wiK : iK ≫ C.g = 0 := by
    ext ⟨y, hy⟩
    change C.g y = 0
    have : y ∈ LinearMap.ker C.g.hom.hom := hrk ▸ hy
    exact this
  have hi : IsLimit (KernelFork.ofι iK wiK) :=
    KernelFork.IsLimit.ofι' iK wiK (fun {A} k hk => by
      have hfac : ∀ a : ↥A, k a ∈ LinearMap.range C.f.hom.hom := by
        intro a
        rw [hrk]
        have h2 : (k ≫ C.g) a = 0 := by rw [hk]; rfl
        exact h2
      exact ⟨FGModuleCat.ofHom (k.hom.hom.codRestrict _ hfac), by
        ext a
        rfl⟩)
  exact {
    K := K
    H := FGModuleCat.of R (↥(⊥ : Submodule R ↥C.X₂))
    i := iK
    π := 0
    wi := wiK
    hi := hi
    wπ := comp_zero
    hπ := by
      have hf' : Epi (hi.lift (KernelFork.ofι C.f C.zero)) := by
        apply ConcreteCategory.epi_of_surjective
        rintro ⟨y, hy⟩
        obtain ⟨a, ha⟩ := hy
        refine ⟨a, ?_⟩
        have hfac : (hi.lift (KernelFork.ofι C.f C.zero)) ≫ iK = C.f :=
          Fork.IsLimit.lift_ι hi
        have h5 : iK ((hi.lift (KernelFork.ofι C.f C.zero)) a) = C.f a := by
          have h6 : ((hi.lift (KernelFork.ofι C.f C.zero)) ≫ iK) a = C.f a := by
            rw [hfac]
          exact h6
        apply Subtype.ext
        change iK ((hi.lift (KernelFork.ofι C.f C.zero)) a) = y
        rw [h5]
        exact ha
      exact CokernelCofork.IsColimit.ofEpiOfIsZero _ hf'
        (FGModuleCat.isZero_iff_subsingleton
          (M := FGModuleCat.of R (↥(⊥ : Submodule R ↥C.X₂))).mpr inferInstance) }

/-- The morphism induced by `g` on the quotient of `X₂` by the range of `f` is a
monomorphism, when the range of `f` is the kernel of `g`: this is checked on
elements, using that the quotient map is surjective. -/
private lemma mono_desc_of_map_shortExact
    {C : ShortComplex (FGModuleCat.{v} R)}
    (hrk : LinearMap.range C.f.hom.hom = LinearMap.ker C.g.hom.hom)
    {Q : FGModuleCat.{v} R} {pQ : C.X₂ ⟶ Q} {wpQ : C.f ≫ pQ = 0}
    (hp : IsColimit (CokernelCofork.ofπ pQ wpQ)) (hpQepi : Epi pQ) :
    Mono (hp.desc (CokernelCofork.ofπ C.g C.zero)) := by
  apply ConcreteCategory.mono_of_injective
  intro z₁ z₂ hz
  obtain ⟨x₁, rfl⟩ := surjective_of_epi (R := R) hpQepi z₁
  obtain ⟨x₂, rfl⟩ := surjective_of_epi (R := R) hpQepi z₂
  have hfac : pQ ≫ hp.desc (CokernelCofork.ofπ C.g C.zero) = C.g :=
    IsColimit.fac hp (CokernelCofork.ofπ C.g C.zero) WalkingParallelPair.one
  have e1 : hp.desc (CokernelCofork.ofπ C.g C.zero) (pQ x₁) = C.g x₁ := by
    have h3 : (pQ ≫ hp.desc (CokernelCofork.ofπ C.g C.zero)) x₁ = C.g x₁ := by
      rw [hfac]
    exact h3
  have e2 : hp.desc (CokernelCofork.ofπ C.g C.zero) (pQ x₂) = C.g x₂ := by
    have h3 : (pQ ≫ hp.desc (CokernelCofork.ofπ C.g C.zero)) x₂ = C.g x₂ := by
      rw [hfac]
    exact h3
  rw [e1, e2] at hz
  have hdiff : x₁ - x₂ ∈ LinearMap.range C.f.hom.hom := by
    rw [hrk]
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact hz
  have hzero : pQ (x₁ - x₂) = 0 := by
    obtain ⟨a, ha⟩ := hdiff
    have h3 : (C.f ≫ pQ) a = 0 := by rw [wpQ]; rfl
    have h4 : pQ (C.f a) = 0 := h3
    rw [← ha]
    exact h4
  have h4 : pQ x₁ - pQ x₂ = 0 := by
    rw [← map_sub]
    exact hzero
  exact sub_eq_zero.mp h4

/-- The right homology data of a complex of finitely generated modules whose image
in all modules is short exact: the opcycles are `X₂` modulo the range of `f` (a
finitely generated module, as a quotient), the homology is zero, and the cokernel
universal property holds because any map out of `X₂` killing `f` factors through
the quotient by the range of `f` already in all modules. -/
private def rightHomologyData_of_map_shortExact
    {C : ShortComplex (FGModuleCat.{v} R)}
    (h : (C.map (ModuleCat.isFG R).ι).ShortExact) : C.RightHomologyData := by
  have hrk : LinearMap.range C.f.hom.hom = LinearMap.ker C.g.hom.hom :=
    h.exact.moduleCat_range_eq_ker
  let Q : FGModuleCat.{v} R := FGModuleCat.of R (↥C.X₂ ⧸ LinearMap.range C.f.hom.hom)
  let pQ : C.X₂ ⟶ Q := FGModuleCat.ofHom (LinearMap.range C.f.hom.hom).mkQ
  have hpQepi : Epi pQ := ConcreteCategory.epi_of_surjective pQ
    (fun z => Submodule.Quotient.mk_surjective _ z)
  have wpQ : C.f ≫ pQ = 0 := by
    ext x
    change (LinearMap.range C.f.hom.hom).mkQ (C.f x) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact LinearMap.mem_range_self _ _
  have hp : IsColimit (CokernelCofork.ofπ pQ wpQ) :=
    CokernelCofork.IsColimit.ofπ' pQ wpQ (fun {A} e he => by
      have hle : LinearMap.range C.f.hom.hom ≤ LinearMap.ker e.hom.hom := by
        intro y hy
        obtain ⟨a, rfl⟩ := hy
        change e (C.f a) = 0
        have h2 : (C.f ≫ e) a = 0 := by rw [he]; rfl
        simpa using h2
      exact ⟨FGModuleCat.ofHom ((LinearMap.range C.f.hom.hom).liftQ e.hom.hom hle), by
        ext x
        rfl⟩)
  exact {
    Q := Q
    H := FGModuleCat.of R (↥(⊥ : Submodule R ↥C.X₂))
    p := pQ
    ι := 0
    wp := wpQ
    hp := hp
    wι := zero_comp
    hι := KernelFork.IsLimit.ofMonoOfIsZero _
      (mono_desc_of_map_shortExact (R := R) hrk hp hpQepi)
      (FGModuleCat.isZero_iff_subsingleton
        (M := FGModuleCat.of R (↥(⊥ : Submodule R ↥C.X₂))).mpr inferInstance) }

/-- A complex of finitely generated modules whose image in all modules is short
exact is short exact: the homology data are the ones supplied by
`leftHomologyData_of_map_shortExact` and `rightHomologyData_of_map_shortExact`,
which share the zero homology object, and monomorphy and epimorphy are detected
on elements in all modules. -/
private lemma shortExact_of_map_shortExact
    {C : ShortComplex (FGModuleCat.{v} R)}
    (h : (C.map (ModuleCat.isFG R).ι).ShortExact) : C.ShortExact := by
  let leftData := leftHomologyData_of_map_shortExact (R := R) h
  let rightData := rightHomologyData_of_map_shortExact (R := R) h
  let homData : C.HomologyData := {
    left := leftData
    right := rightData
    iso := Iso.refl _
    comm := by
      ext ⟨y, hy⟩
      symm
      change (LinearMap.range C.f.hom.hom).mkQ y = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hy }
  exact {
    exact := ⟨⟨homData, FGModuleCat.isZero_iff_subsingleton
        (M := FGModuleCat.of R (↥(⊥ : Submodule R ↥C.X₂))).mpr inferInstance⟩⟩
    mono_f := ConcreteCategory.mono_of_injective C.f h.moduleCat_injective_f
    epi_g := ConcreteCategory.epi_of_surjective C.g h.moduleCat_surjective_g }
/-- **Short exactness of a complex of finitely generated modules is detected in all
modules**: over any ring, a short complex of finitely generated modules is short
exact if and only if its image under the inclusion into all modules is short exact.

The proof does not go through preservation of finite limits or colimits, which is
only available over a noetherian ring.  Instead, both directions are checked on
elements, with cyclic modules detecting exactness: a map out of a finitely generated
module is injective or surjective as soon as it is so after composition with maps
out of, or into, the cyclic submodules and quotients generated by single elements,
and the kernel and cokernel universal properties are supplied by the range of `f`
and the quotient by that range, using that exactness in all modules identifies the
range of `f` with the kernel of `g`. -/
theorem shortExact_map_isFG_ι_iff {C : ShortComplex (FGModuleCat.{v} R)} :
    (C.map (ModuleCat.isFG R).ι).ShortExact ↔ C.ShortExact := by
  constructor
  · intro h
    exact shortExact_of_map_shortExact (R := R) h
  · intro hC
    have hex : Function.Exact (C.map (ModuleCat.isFG R).ι).f
        (C.map (ModuleCat.isFG R).ι).g := by
      intro x
      constructor
      · intro hx
        have hx0 : C.g x = 0 := hx
        have := hC.exact.hasHomology
        let A : FGModuleCat.{v} R := FGModuleCat.of R (↥(Submodule.span R {x}))
        have : Module.Finite R (↥(Submodule.span R {x})) :=
          Module.Finite.iff_fg.mpr (Submodule.fg_span_singleton x)
        let incl : A ⟶ C.X₂ := FGModuleCat.ofHom (Submodule.span R {x}).subtype
        have hcomp : incl ≫ C.g = 0 :=
          (FGModuleCat.span_singleton_subtype_comp_eq_zero_iff C.X₂ x C.g).2 hx0
        let cyc := C.liftCycles incl hcomp
        obtain ⟨y, hy⟩ := surjective_of_epi (R := R) (e := C.toCycles) hC.exact.epi_toCycles
          (cyc ⟨x, Submodule.mem_span_singleton_self x⟩)
        refine ⟨y, ?_⟩
        have h2 : C.iCycles (cyc ⟨x, Submodule.mem_span_singleton_self x⟩) = x := by
          have h3 : (cyc ≫ C.iCycles) ⟨x, Submodule.mem_span_singleton_self x⟩ =
              incl ⟨x, Submodule.mem_span_singleton_self x⟩ := by
            rw [C.liftCycles_i]
          exact h3
        have h1 : C.f y = C.iCycles (cyc ⟨x, Submodule.mem_span_singleton_self x⟩) := by
          have h3 : (C.toCycles ≫ C.iCycles) y = C.f y := by rw [C.toCycles_i]
          rw [CategoryTheory.comp_apply, hy] at h3
          exact h3.symm
        change C.f y = x
        rw [h1, h2]
      · rintro ⟨y, rfl⟩
        change C.g (C.f y) = 0
        have h9 : (C.f ≫ C.g) y = (0 : C.X₁ ⟶ C.X₃) y := by rw [C.zero]
        exact h9
    have : Mono C.f := hC.mono_f
    exact ModuleCat.shortComplex_shortExact _ hex
      (FGModuleCat.injective_of_mono C.f)
      (surjective_of_epi (R := R) (e := C.g) hC.epi_g)

end TauCeti
