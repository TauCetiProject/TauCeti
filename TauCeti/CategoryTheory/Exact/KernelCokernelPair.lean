/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ShortComplex.Biproduct
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Kernels
public import TauCeti.CategoryTheory.Limits.Shapes.Kernels

/-!
# Kernel–cokernel pairs

A *kernel–cokernel pair* in a category with zero morphisms is a pair of composable morphisms
`X ⟶ Y ⟶ Z` with zero composite in which the first morphism is a kernel of the second **and**
the second is a cokernel of the first. Following Bühler, the first morphism of such a pair is
called its *inflation* and the second its *deflation*. Quillen exact structures are, by
definition, isomorphism-closed classes of such pairs, so this file supplies the objects an
`ExactStructure` will range over, together with the calculus those axioms are stated in.

The point of the notion is that it makes sense in an arbitrary additive category: neither
kernels nor cokernels are assumed to exist, so the two universal properties are asserted
explicitly rather than read off from ambient (co)completeness. In a balanced preadditive
category with homology the notion coincides with Mathlib's
`CategoryTheory.ShortComplex.ShortExact`; that comparison is
`TauCeti.isKernelCokernelPair_iff_shortExact`.

## Main definitions

* `TauCeti.IsKernelCokernelPair`: the predicate on a `CategoryTheory.ShortComplex` saying that
  its two morphisms form a kernel–cokernel pair. Its noncomputable accessors
  `TauCeti.IsKernelCokernelPair.fIsKernel` and `TauCeti.IsKernelCokernelPair.gIsCokernel`
  produce the two universal properties.
* `TauCeti.IsKernelCokernelPair.lift` and `TauCeti.IsKernelCokernelPair.desc`: the two
  factorizations, with their defining equations and their uniqueness.
* `TauCeti.IsKernelCokernelPair.splittingOfSection`: the splitting of a kernel–cokernel pair
  determined by a section of its deflation.

## Main results

* `TauCeti.IsKernelCokernelPair.existsUnique_hom_of_comp_eq_zero`: a map of middle terms
  preserving the kernels extends uniquely to a morphism of kernel–cokernel pairs.
* `TauCeti.IsKernelCokernelPair.exists_retract`: in an idempotent complete category, a
  retraction of the middle term whose projector preserves the kernel extends to a retraction
  of short complexes.
* `CategoryTheory.ShortComplex.ShortExact.of_map`: a functor reflecting the relevant
  (co)limits reflects short exactness.
* `TauCeti.IsKernelCokernelPair.of_iso` and `TauCeti.isKernelCokernelPair_iff_of_iso`: the
  class of kernel–cokernel pairs is closed under isomorphism of short complexes, as an exact
  structure requires.
* `TauCeti.IsKernelCokernelPair.map`: a functor preserving the two relevant (co)limits carries
  kernel–cokernel pairs to kernel–cokernel pairs, and
  `TauCeti.IsKernelCokernelPair.of_map`: a functor reflecting the relevant (co)limits
  reflects them.
* `TauCeti.IsKernelCokernelPair.op`, `TauCeti.isKernelCokernelPair_op_iff` and
  `TauCeti.isKernelCokernelPair_unop_iff`: the notion is self-dual, which is what makes the
  Bühler axioms transport to the opposite category.
* `TauCeti.IsKernelCokernelPair.isPushout_of_isZero`: the square of the deflation of a
  kernel–cokernel pair against a zero object is a pushout, by
  `CategoryTheory.IsPushout.of_isColimit_cokernelCofork`.
* `TauCeti.IsKernelCokernelPair.of_isIso_f_of_isZero` and
  `TauCeti.IsKernelCokernelPair.of_isIso_g_of_isZero`: an isomorphism is both an inflation and
  a deflation.
* `TauCeti.IsKernelCokernelPair.of_splitting` and
  `TauCeti.IsKernelCokernelPair.of_hasBinaryBiproduct`: split short complexes, in particular
  `X₁ ⟶ X₁ ⊞ X₂ ⟶ X₂`, are kernel–cokernel pairs. These are the conflations of the split
  exact structure.
* `TauCeti.IsKernelCokernelPair.biprod`: a direct sum of kernel–cokernel pairs is a
  kernel–cokernel pair.
* `TauCeti.IsKernelCokernelPair.hasHomology`: with a zero object, a kernel–cokernel pair has
  homology, with no balancedness or (co)completeness assumption. A kernel–cokernel pair with
  homology is short exact in any category with zero morphisms
  (`TauCeti.IsKernelCokernelPair.shortExact`), so every conflation of an exact category is.
* `TauCeti.isKernelCokernelPair_iff_shortExact`: in a balanced preadditive category the
  kernel–cokernel pairs among the short complexes with homology are exactly the short exact
  ones. These are the conflations of the canonical exact structure on an abelian category.
## Implementation notes

`IsKernelCokernelPair` is a `Prop` whose fields are `Nonempty` universal properties, following
`CategoryTheory.IsPushout`. A class of conflations must be a class in the set-theoretic sense,
so membership has to be a proposition; the universal properties are recovered by choice, which
is harmless because `CategoryTheory.Limits.IsLimit` is a subsingleton.

`of_isIso_f_of_isZero` and `of_isIso_g_of_isZero` are proved directly rather than deduced from
`CategoryTheory.ShortComplex.Splitting.ofIsIsoOfIsZero` and its sibling together with
`of_splitting`, which would need a preadditive category with a zero object. The direct proofs
are no longer, and they keep these two statements — Bühler's axiom E0, that an isomorphism is
both an inflation and a deflation — in the same bare `CategoryTheory.Limits.HasZeroMorphisms`
generality as the rest of the core API. For the same reason `of_hasBinaryBiproduct` and
`biprod` are stated for a bare `CategoryTheory.Limits.HasZeroMorphisms` category with the
biproducts they mention: Mathlib's `CategoryTheory.Limits.biprod.isKernelSndKernelFork` and
its siblings already provide the witnesses there, so routing through `of_splitting` would
gratuitously assume a preadditive category with a zero object.

## References

* Theo Bühler, *Exact categories*, Expositiones Mathematicae **28** (2010), 1–69,
  <https://arxiv.org/abs/0811.1480>. Definition 2.1 and Remarks 2.2–2.8 fix the notion of a
  kernel–cokernel pair and the axioms an exact structure imposes on a class of them.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits

universe v v' u u'

variable {C : Type u} [Category.{v} C]

section HasZeroMorphisms

variable [HasZeroMorphisms C] {S S₁ S₂ : ShortComplex C}

/-- A short complex `S : X₁ ⟶ X₂ ⟶ X₃` is a **kernel–cokernel pair** when `S.f` is a kernel of
`S.g` and `S.g` is a cokernel of `S.f`. This is Bühler's notion of a kernel–cokernel pair; the
conflations of a Quillen exact structure are an isomorphism-closed class of these. -/
structure IsKernelCokernelPair (S : ShortComplex C) : Prop where
  /-- `S.f` is a kernel of `S.g`. -/
  nonempty_fIsKernel : Nonempty (IsLimit (KernelFork.ofι S.f S.zero))
  /-- `S.g` is a cokernel of `S.f`. -/
  nonempty_gIsCokernel : Nonempty (IsColimit (CokernelCofork.ofπ S.g S.zero))

namespace IsKernelCokernelPair

/-- The universal property exhibiting `S.f` as a kernel of `S.g`. -/
noncomputable def fIsKernel (h : IsKernelCokernelPair S) :
    IsLimit (KernelFork.ofι S.f S.zero) :=
  h.nonempty_fIsKernel.some

/-- The universal property exhibiting `S.g` as a cokernel of `S.f`. -/
noncomputable def gIsCokernel (h : IsKernelCokernelPair S) :
    IsColimit (CokernelCofork.ofπ S.g S.zero) :=
  h.nonempty_gIsCokernel.some

/-- The inflation of a kernel–cokernel pair is a monomorphism. -/
theorem mono_f (h : IsKernelCokernelPair S) : Mono S.f :=
  mono_of_isLimit_fork h.fIsKernel

/-- The deflation of a kernel–cokernel pair is an epimorphism. -/
theorem epi_g (h : IsKernelCokernelPair S) : Epi S.g :=
  epi_of_isColimit_cofork h.gIsCokernel

section Factorizations

variable {A : C}

/-- The factorization through the kernel `S.f` of a morphism into `S.X₂` killed by `S.g`. -/
noncomputable def lift (h : IsKernelCokernelPair S) (k : A ⟶ S.X₂) (hk : k ≫ S.g = 0) :
    A ⟶ S.X₁ :=
  (KernelFork.IsLimit.lift' h.fIsKernel k hk).val

/-- The kernel factorization `lift` satisfies `lift ≫ S.f = k`. -/
@[reassoc (attr := simp)]
theorem lift_f (h : IsKernelCokernelPair S) (k : A ⟶ S.X₂) (hk : k ≫ S.g = 0) :
    h.lift k hk ≫ S.f = k :=
  (KernelFork.IsLimit.lift' h.fIsKernel k hk).property

/-- `IsKernelCokernelPair.lift` is the unique factorization through `S.f`. -/
theorem eq_lift (h : IsKernelCokernelPair S) (k : A ⟶ S.X₂) (hk : k ≫ S.g = 0) (l : A ⟶ S.X₁)
    (hl : l ≫ S.f = k) : l = h.lift k hk := by
  have := h.mono_f
  rw [← cancel_mono S.f, hl, h.lift_f]

/-- The factorization through the cokernel `S.g` of a morphism out of `S.X₂` killed by `S.f`. -/
noncomputable def desc (h : IsKernelCokernelPair S) (k : S.X₂ ⟶ A) (hk : S.f ≫ k = 0) :
    S.X₃ ⟶ A :=
  (CokernelCofork.IsColimit.desc' h.gIsCokernel k hk).val

/-- The cokernel factorization `desc` satisfies `S.g ≫ desc = k`. -/
@[reassoc (attr := simp)]
theorem g_desc (h : IsKernelCokernelPair S) (k : S.X₂ ⟶ A) (hk : S.f ≫ k = 0) :
    S.g ≫ h.desc k hk = k :=
  (CokernelCofork.IsColimit.desc' h.gIsCokernel k hk).property

/-- `IsKernelCokernelPair.desc` is the unique factorization through `S.g`. -/
theorem eq_desc (h : IsKernelCokernelPair S) (k : S.X₂ ⟶ A) (hk : S.f ≫ k = 0) (l : S.X₃ ⟶ A)
    (hl : S.g ≫ l = k) : l = h.desc k hk := by
  have := h.epi_g
  rw [← cancel_epi S.g, hl, h.g_desc]

end Factorizations

section

open CategoryTheory.Category

/-- A map of middle terms extends uniquely when it preserves the specified kernels. -/
theorem existsUnique_hom_of_comp_eq_zero {T : ShortComplex C}
    (hS : IsKernelCokernelPair S)
    (hT : IsKernelCokernelPair T) (f : S.X₂ ⟶ T.X₂) (w : S.f ≫ f ≫ T.g = 0) :
    ∃! φ : S ⟶ T, φ.τ₂ = f := by
  let a := hT.lift (S.f ≫ f) (by rwa [assoc])
  let b := hS.desc (f ≫ T.g) w
  refine ⟨ShortComplex.homMk a f b (hT.lift_f _ _) (hS.g_desc _ _).symm, rfl, ?_⟩
  intro ψ hψ
  refine ShortComplex.hom_ext _ _ ?_ hψ ?_
  · exact hT.eq_lift _ _ _ (by rw [ψ.comm₁₂, hψ])
  · exact hS.eq_desc _ _ _ (by rw [← ψ.comm₂₃, hψ])

/-- In an idempotent complete category, let `X` be a retract of the middle term of a
kernel–cokernel pair `S`. If the corresponding projector preserves the kernel, then `X` is the
middle term of a short complex that is a retract of `S` via the given retraction on middle terms. -/
theorem exists_retract [IsIdempotentComplete C] (h : IsKernelCokernelPair S)
    {X : C} (r : Retract X S.X₂) (hw : S.f ≫ r.r ≫ r.i ≫ S.g = 0) :
    ∃ (A B : C) (i : A ⟶ X) (p : X ⟶ B) (w : i ≫ p = 0)
      (d : Retract (ShortComplex.mk i p w) S), d.i.τ₂ = r.i ∧ d.r.τ₂ = r.r := by
  obtain ⟨e, he, hu⟩ := h.existsUnique_hom_of_comp_eq_zero h (r.r ≫ r.i) (by rwa [assoc])
  have hee : e ≫ e = e := hu _ (by simp [he])
  obtain ⟨A, iA, pA, hiA, hpA⟩ := IsIdempotentComplete.idempotents_split _ e.τ₁
    (congrArg (fun φ : S ⟶ S ↦ φ.τ₁) hee)
  obtain ⟨B, iB, pB, hiB, hpB⟩ := IsIdempotentComplete.idempotents_split _ e.τ₃
    (congrArg (fun φ : S ⟶ S ↦ φ.τ₃) hee)
  have wf : iA ≫ S.f = (iA ≫ S.f ≫ r.r) ≫ r.i := by
    rw [assoc, assoc, ← he, ← e.comm₁₂, ← hpA, ← assoc, ← assoc, hiA, id_comp]
  have wg : (r.i ≫ S.g) = (r.i ≫ S.g ≫ pB) ≫ iB := by
    rw [assoc, assoc, hpB, ← e.comm₂₃, he, ← assoc, ← assoc, r.retract, id_comp]
  have w : (iA ≫ S.f ≫ r.r) ≫ r.i ≫ S.g ≫ pB = 0 := by
    rw [← assoc, ← wf, assoc, S.zero_assoc, zero_comp, comp_zero]
  refine ⟨A, B, _, _, w, ⟨ShortComplex.homMk iA r.i iB wf wg,
    ShortComplex.homMk pA r.r pB ?_ ?_, ?_⟩, rfl, rfl⟩
  · dsimp only
    rw [← assoc, hpA, e.comm₁₂_assoc, he, assoc, r.retract, comp_id]
  · dsimp only
    rw [← assoc, ← he, e.comm₂₃_assoc, ← hpB, assoc, hiB, comp_id]
  · ext <;> simp [hiA, hiB]

end

/-- **The cokernel square of a kernel–cokernel pair against a zero object is a pushout**: for a
kernel–cokernel pair `X₁ ⟶ X₂ ⟶ X₃` and a zero object `Y`, the square with `X₁ ⟶ Y ⟶ X₃` is a
pushout square, as `X₂ ⟶ X₃` is a cokernel of `X₁ ⟶ X₂`. -/
theorem isPushout_of_isZero (h : IsKernelCokernelPair S) {Y : C} (hY : IsZero Y) :
    IsPushout S.f (0 : S.X₁ ⟶ Y) S.g (0 : Y ⟶ S.X₃) :=
  IsPushout.of_isColimit_cokernelCofork h.gIsCokernel hY

open ZeroObject in
/-- **A kernel–cokernel pair has homology** in a category with a zero object: the cycles are the
first term, the opcycles are the last term, and the homology is zero. -/
theorem hasHomology [HasZeroObject C] (h : IsKernelCokernelPair S) : S.HasHomology := by
  have := h.mono_f
  have := h.epi_g
  have hlift : h.fIsKernel.lift (KernelFork.ofι S.f S.zero) = 𝟙 S.X₁ :=
    Fork.IsLimit.hom_ext h.fIsKernel (by simp)
  have hdesc : h.gIsCokernel.desc (CokernelCofork.ofπ S.g S.zero) = 𝟙 S.X₃ :=
    Cofork.IsColimit.hom_ext h.gIsCokernel (by simp)
  have hepi : Epi (h.fIsKernel.lift (KernelFork.ofι S.f S.zero)) := by
    rw [hlift]; exact (inferInstance : Epi (𝟙 S.X₁))
  have hmono : Mono (h.gIsCokernel.desc (CokernelCofork.ofπ S.g S.zero)) := by
    rw [hdesc]; exact (inferInstance : Mono (𝟙 S.X₃))
  exact .mk'
    { left :=
        { K := S.X₁
          H := 0
          i := S.f
          π := 0
          wi := S.zero
          hi := h.fIsKernel
          wπ := comp_zero
          hπ := CokernelCofork.IsColimit.ofEpiOfIsZero _ hepi (isZero_zero C) }
      right :=
        { Q := S.X₃
          H := 0
          p := S.g
          ι := 0
          wp := S.zero
          hp := h.gIsCokernel
          wι := zero_comp
          hι := KernelFork.IsLimit.ofMonoOfIsZero _ hmono (isZero_zero C) }
      iso := Iso.refl _
      comm := by simp }

/-- A kernel–cokernel pair with homology is a short exact short complex. -/
theorem shortExact [S.HasHomology] (h : IsKernelCokernelPair S) : S.ShortExact := by
  -- The cycles factor through the kernel `S.f`, which the opcycles projection kills.
  refine .mk' (S.exact_iff_iCycles_pOpcycles_zero.2 ?_) h.mono_f h.epi_g
  rw [← h.lift_f S.iCycles S.iCycles_g, Category.assoc, S.f_pOpcycles, comp_zero]

/-- Being a kernel–cokernel pair is invariant under isomorphism of short complexes; this is the
closure property an exact structure demands of its class of conflations. -/
theorem of_iso (h : IsKernelCokernelPair S₁) (e : S₁ ≅ S₂) : IsKernelCokernelPair S₂ where
  nonempty_fIsKernel := ⟨IsKernel.ofIso _ h.fIsKernel _ (asIso e.hom.τ₂) (asIso e.hom.τ₃)
    (asIso e.hom.τ₁) e.hom.comm₂₃ (by simpa using e.hom.comm₁₂)⟩
  nonempty_gIsCokernel := ⟨IsCokernel.ofIso _ h.gIsCokernel _ (asIso e.hom.τ₁) (asIso e.hom.τ₂)
    (asIso e.hom.τ₃) e.hom.comm₁₂ (by simpa using e.hom.comm₂₃)⟩

/-- A retract of a kernel–cokernel pair, in the category of short complexes, is a kernel–cokernel
pair. -/
theorem of_retract (h : IsKernelCokernelPair S₂) (e : Retract S₁ S₂) :
    IsKernelCokernelPair S₁ := by
  have h₁ : e.i.τ₁ ≫ e.r.τ₁ = 𝟙 _ := (e.map ShortComplex.π₁).retract
  have h₂ : e.i.τ₂ ≫ e.r.τ₂ = 𝟙 _ := (e.map ShortComplex.π₂).retract
  have h₃ : e.i.τ₃ ≫ e.r.τ₃ = 𝟙 _ := (e.map ShortComplex.π₃).retract
  have := h.mono_f
  have := h.epi_g
  have : IsSplitMono e.i.τ₁ := ⟨⟨e.r.τ₁, h₁⟩⟩
  have : IsSplitEpi e.r.τ₃ := ⟨⟨e.i.τ₃, h₃⟩⟩
  have : Mono S₁.f := by
    have : Mono (S₁.f ≫ e.i.τ₂) := by rw [← e.i.comm₁₂]; exact mono_comp _ _
    exact mono_of_mono S₁.f e.i.τ₂
  have : Epi S₁.g := by
    have : Epi (e.r.τ₂ ≫ S₁.g) := by rw [e.r.comm₂₃]; exact epi_comp _ _
    exact epi_of_epi e.r.τ₂ S₁.g
  -- A morphism killed by `S₁.g` is pushed into `S₂.X₂`, lifted through `S₂.f` and retracted.
  have hk {W : C} {k : W ⟶ S₁.X₂} (hk : k ≫ S₁.g = 0) : (k ≫ e.i.τ₂) ≫ S₂.g = 0 := by
    rw [Category.assoc, e.i.comm₂₃, reassoc_of% hk, zero_comp]
  have lift_f {W : C} (k : W ⟶ S₁.X₂) (hk' : k ≫ S₁.g = 0) :
      (h.lift _ (hk hk') ≫ e.r.τ₁) ≫ S₁.f = k := by
    rw [Category.assoc, e.r.comm₁₂, h.lift_f_assoc, Category.assoc, h₂, Category.comp_id]
  -- Dually, a morphism killed by `S₁.f` is retracted, descended through `S₂.g` and pushed back.
  have hd {W : C} {k : S₁.X₂ ⟶ W} (hk : S₁.f ≫ k = 0) : S₂.f ≫ e.r.τ₂ ≫ k = 0 := by
    rw [← Category.assoc, ← e.r.comm₁₂, Category.assoc, hk, comp_zero]
  have g_desc {W : C} (k : S₁.X₂ ⟶ W) (hk' : S₁.f ≫ k = 0) :
      S₁.g ≫ e.i.τ₃ ≫ h.desc _ (hd hk') = k := by
    rw [← Category.assoc, ← e.i.comm₂₃, Category.assoc, h.g_desc, ← Category.assoc, h₂,
      Category.id_comp]
  exact
    { nonempty_fIsKernel := ⟨KernelFork.IsLimit.ofι _ _ (fun k hk' ↦ h.lift _ (hk hk') ≫ e.r.τ₁)
        lift_f (fun k hk' l hl ↦ by rw [← cancel_mono S₁.f, hl, lift_f k hk'])⟩
      nonempty_gIsCokernel := ⟨CokernelCofork.IsColimit.ofπ _ _
        (fun k hk' ↦ e.i.τ₃ ≫ h.desc _ (hd hk')) g_desc
        (fun k hk' l hl ↦ by rw [← cancel_epi S₁.g, hl, g_desc k hk'])⟩ }

/-- A functor preserving zero morphisms and the two relevant (co)limits — for instance an
equivalence, or an exact functor between abelian categories — carries kernel–cokernel pairs to
kernel–cokernel pairs. -/
theorem map {D : Type u'} [Category.{v'} D] [HasZeroMorphisms D] (h : IsKernelCokernelPair S)
    (F : C ⥤ D) [F.PreservesZeroMorphisms] [PreservesLimit (parallelPair S.g 0) F]
    [PreservesColimit (parallelPair S.f 0) F] : IsKernelCokernelPair (S.map F) :=
  ⟨⟨KernelFork.mapIsLimit _ h.fIsKernel F⟩, ⟨CokernelCofork.mapIsColimit _ h.gIsCokernel F⟩⟩

/-- A functor reflecting the kernel and cokernel diagrams detects kernel–cokernel pairs. -/
theorem of_map {D : Type u'} [Category.{v'} D] [HasZeroMorphisms D] (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [ReflectsLimit (parallelPair S.g 0) F]
    [ReflectsColimit (parallelPair S.f 0) F] (h : IsKernelCokernelPair (S.map F)) :
    IsKernelCokernelPair S :=
  ⟨⟨isLimitOfReflects F ((isLimitMapConeForkEquiv' F S.zero).symm h.fIsKernel)⟩,
    ⟨isColimitOfReflects F ((isColimitMapCoconeCoforkEquiv' F S.zero).symm h.gIsCokernel)⟩⟩

/-- A short complex whose first morphism is an isomorphism and whose last object is zero is a
kernel–cokernel pair: an isomorphism is an inflation. -/
theorem of_isIso_f_of_isZero (S : ShortComplex C) [IsIso S.f] (h₃ : IsZero S.X₃) :
    IsKernelCokernelPair S where
  nonempty_fIsKernel := ⟨KernelFork.IsLimit.ofι' _ _ fun k _ => ⟨k ≫ inv S.f, by simp⟩⟩
  nonempty_gIsCokernel := ⟨CokernelCofork.IsColimit.ofEpiOfIsZero _ inferInstance h₃⟩

/-- A short complex whose second morphism is an isomorphism and whose first object is zero is a
kernel–cokernel pair: an isomorphism is a deflation. -/
theorem of_isIso_g_of_isZero (S : ShortComplex C) [IsIso S.g] (h₁ : IsZero S.X₁) :
    IsKernelCokernelPair S where
  nonempty_fIsKernel := ⟨KernelFork.IsLimit.ofMonoOfIsZero _ inferInstance h₁⟩
  nonempty_gIsCokernel := ⟨CokernelCofork.IsColimit.ofπ' _ _ fun k _ => ⟨inv S.g ≫ k, by simp⟩⟩

/-- The opposite of a kernel–cokernel pair is a kernel–cokernel pair. -/
theorem op (h : IsKernelCokernelPair S) : IsKernelCokernelPair S.op :=
  ⟨⟨CokernelCofork.IsColimit.ofπOp S.g S.zero h.gIsCokernel⟩,
    ⟨KernelFork.IsLimit.ofιOp S.f S.zero h.fIsKernel⟩⟩

/-- The un-opposite of a kernel–cokernel pair is a kernel–cokernel pair. -/
theorem unop {S : ShortComplex Cᵒᵖ} (h : IsKernelCokernelPair S) :
    IsKernelCokernelPair S.unop :=
  ⟨⟨CokernelCofork.IsColimit.ofπUnop S.g S.zero h.gIsCokernel⟩,
    ⟨KernelFork.IsLimit.ofιUnop S.f S.zero h.fIsKernel⟩⟩

/-- The biproduct short complex `X₁ ⟶ X₁ ⊞ X₂ ⟶ X₂` is a kernel–cokernel pair. -/
theorem of_hasBinaryBiproduct (X₁ X₂ : C) [HasBinaryBiproduct X₁ X₂] :
    IsKernelCokernelPair (ShortComplex.mk (biprod.inl : X₁ ⟶ _) (biprod.snd : _ ⟶ X₂) (by simp)) :=
  ⟨⟨biprod.isKernelSndKernelFork X₁ X₂⟩, ⟨biprod.isCokernelInlCokernelFork X₁ X₂⟩⟩

/-- A direct sum of two kernel–cokernel pairs is a kernel–cokernel pair. -/
theorem biprod [HasBinaryBiproduct S₁.X₁ S₂.X₁] [HasBinaryBiproduct S₁.X₂ S₂.X₂]
    [HasBinaryBiproduct S₁.X₃ S₂.X₃] (h₁ : IsKernelCokernelPair S₁)
    (h₂ : IsKernelCokernelPair S₂) :
    IsKernelCokernelPair (S₁.biprod S₂) := by
  -- The projection lemmas cannot rewrite this dependent predicate: its kernel and cokernel
  -- forks also depend on the composite-zero proof. Expose the short complex once here.
  change IsKernelCokernelPair
    (ShortComplex.mk (biprod.map S₁.f S₂.f) (biprod.map S₁.g S₂.g)
      (S₁.biprod S₂).zero)
  have := h₁.mono_f
  have := h₂.mono_f
  have := h₁.epi_g
  have := h₂.epi_g
  exact
    { nonempty_fIsKernel := ⟨KernelFork.IsLimit.ofι' _ _ fun k hk =>
        ⟨biprod.lift
          (h₁.lift (k ≫ biprod.fst) (by
            rw [Category.assoc, ← biprod.map_fst S₁.g S₂.g, ← Category.assoc, hk,
              zero_comp]))
          (h₂.lift (k ≫ biprod.snd) (by
            rw [Category.assoc, ← biprod.map_snd S₁.g S₂.g, ← Category.assoc, hk,
              zero_comp])),
          by apply biprod.hom_ext <;> simp⟩⟩
      nonempty_gIsCokernel := ⟨CokernelCofork.IsColimit.ofπ' _ _ fun k hk =>
        ⟨biprod.desc
          (h₁.desc (biprod.inl ≫ k) (by
            rw [← Category.assoc, ← biprod.inl_map S₁.f S₂.f, Category.assoc, hk,
              comp_zero]))
          (h₂.desc (biprod.inr ≫ k) (by
            rw [← Category.assoc, ← biprod.inr_map S₁.f S₂.f, Category.assoc, hk,
              comp_zero])),
          by apply biprod.hom_ext' <;> simp⟩⟩ }

end IsKernelCokernelPair

/-- Being a kernel–cokernel pair only depends on the isomorphism class of a short complex. -/
theorem isKernelCokernelPair_iff_of_iso (e : S₁ ≅ S₂) :
    IsKernelCokernelPair S₁ ↔ IsKernelCokernelPair S₂ :=
  ⟨fun h => h.of_iso e, fun h => h.of_iso e.symm⟩

/-- A short complex is a kernel–cokernel pair if and only if its opposite is; the notion is
self-dual. -/
@[simp]
theorem isKernelCokernelPair_op_iff : IsKernelCokernelPair S.op ↔ IsKernelCokernelPair S :=
  ⟨fun h => h.unop.of_iso S.opUnop, fun h => h.op⟩

/-- A short complex in `Cᵒᵖ` is a kernel–cokernel pair if and only if its un-opposite is; the
notion is self-dual. -/
@[simp]
theorem isKernelCokernelPair_unop_iff {S : ShortComplex Cᵒᵖ} :
    IsKernelCokernelPair S.unop ↔ IsKernelCokernelPair S :=
  ⟨fun h => h.op.of_iso S.unopOp, fun h => h.unop⟩

end HasZeroMorphisms

section Preadditive

variable [Preadditive C] {S : ShortComplex C}

namespace IsKernelCokernelPair

/-- A split short complex is a kernel–cokernel pair. These are the conflations of the split
exact structure on an additive category. -/
theorem of_splitting (s : S.Splitting) : IsKernelCokernelPair S where
  nonempty_fIsKernel := ⟨KernelFork.IsLimit.ofι S.f S.zero
    (fun k _ => k ≫ s.r)
    (fun k hk => by simp only [Category.assoc, s.r_f, Preadditive.comp_sub, Category.comp_id,
      sub_eq_self, reassoc_of% hk, zero_comp])
    (fun k _ l hl => by simp only [← hl, Category.assoc, s.f_r, Category.comp_id])⟩
  nonempty_gIsCokernel := ⟨CokernelCofork.IsColimit.ofπ S.g S.zero
    (fun k _ => s.s ≫ k)
    (fun k hk => by simp only [s.g_s_assoc, Preadditive.sub_comp, Category.id_comp, sub_eq_self,
      Category.assoc, hk, comp_zero])
    (fun k _ l hl => by simp only [← hl, s.s_g_assoc])⟩

/-- **A kernel–cokernel pair whose deflation admits a section is split.** The retraction is the
factorization of `𝟙 - S.g ≫ s` through the kernel `S.f`.

Mathlib's `CategoryTheory.ShortComplex.Splitting.ofExactOfSection` proves this for an exact short
complex in a *balanced* category; here the kernel–cokernel hypothesis replaces balancedness, so
the statement applies inside an arbitrary additive category carrying an exact structure. -/
noncomputable def splittingOfSection (h : IsKernelCokernelPair S) (s : S.X₃ ⟶ S.X₂)
    (hs : s ≫ S.g = 𝟙 S.X₃) : S.Splitting where
  r := h.lift (𝟙 S.X₂ - S.g ≫ s)
    (by simp [hs])
  s := s
  f_r := by
    have := h.mono_f
    rw [← cancel_mono S.f]
    simp [h.lift_f]
  s_g := hs
  id := by rw [h.lift_f, sub_add_cancel]

@[simp] theorem splittingOfSection_s (h : IsKernelCokernelPair S) (s : S.X₃ ⟶ S.X₂)
    (hs : s ≫ S.g = 𝟙 S.X₃) : (h.splittingOfSection s hs).s = s := (rfl)

@[simp] theorem splittingOfSection_r (h : IsKernelCokernelPair S) (s : S.X₃ ⟶ S.X₂)
    (hs : s ≫ S.g = 𝟙 S.X₃) :
    (h.splittingOfSection s hs).r = h.lift (𝟙 S.X₂ - S.g ≫ s) (by simp [hs]) := (rfl)

/-- In a balanced preadditive category, a short exact short complex is a kernel–cokernel
pair. -/
theorem of_shortExact [Balanced C] (h : S.ShortExact) : IsKernelCokernelPair S :=
  ⟨⟨h.fIsKernel⟩, ⟨h.gIsCokernel⟩⟩

end IsKernelCokernelPair

/-- **In a balanced preadditive category the kernel–cokernel pairs among the short complexes
with homology are exactly the short exact ones.** This identifies the conflations of the
canonical exact structure of an abelian category with Mathlib's
`CategoryTheory.ShortComplex.ShortExact`. -/
theorem isKernelCokernelPair_iff_shortExact [Balanced C] (S : ShortComplex C) [S.HasHomology] :
    IsKernelCokernelPair S ↔ S.ShortExact :=
  ⟨fun h => h.shortExact, fun h => .of_shortExact h⟩

end Preadditive

/-- A zero-preserving functor to a balanced preadditive category reflects short exactness
when it reflects the kernel and cokernel diagrams of the complex. -/
theorem _root_.CategoryTheory.ShortComplex.ShortExact.of_map [HasZeroMorphisms C] [HasZeroObject C]
    {S : ShortComplex C}
    {D : Type u'} [Category.{v'} D] [Preadditive D] [Balanced D] (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [ReflectsLimit (parallelPair S.g 0) F]
    [ReflectsColimit (parallelPair S.f 0) F] (h : (S.map F).ShortExact) : S.ShortExact := by
  have hp := IsKernelCokernelPair.of_map F (IsKernelCokernelPair.of_shortExact h)
  have := hp.hasHomology
  exact hp.shortExact

end TauCeti
