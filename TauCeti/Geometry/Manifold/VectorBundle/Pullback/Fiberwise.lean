/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Pullback

/-!
# Composing families of fibrewise maps out of pullback bundles

Let `f : B' → B` be a `C^n` map, `E` and `E'` fibre bundles over `B` and `U` a fibre bundle over
`B'`. A family of maps `ψ x : E' (f x) → U x` is a fibrewise map from the pullback `f *ᵖ E'` to `U`.
If it induces a `C^n` map of total spaces, and so does a family `φ b : E b → E' b` over `B`, then so
do the composites `x ↦ ψ x ∘ φ (f x)`, from `f *ᵖ E` to `U`
(`Bundle.Pullback.contMDiff_fiberwise_comp`). The same holds when `φ` is itself a family out of a
pullback `g *ᵖ E` along a second map `g`, the composites being a family out of `(g ∘ f) *ᵖ E`
(`Bundle.Pullback.contMDiff_fiberwise_comp_comp`), and a family out of the pullback along the
identity is one out of the bundle itself (`Bundle.Pullback.contMDiff_fiberwise_of_pullback_id`).
The fibrewise maps need not be linear.

The composites are given as families `θ` with `θ x v = ψ x (φ (f x) v)`, because the fibres
`(f *ᵖ E) x` and `E (f x)` agree only by definition.

## References

* D. Husemoller, *Fibre Bundles*, 3rd ed., Graduate Texts in Mathematics 20, Springer, 1994,
  Chapter 2 (induced bundles).
-/

public section

open Bundle
open scoped Manifold

namespace Bundle.Pullback

variable {𝕜 F F' G EM EM' EM'' H H' H'' B B' B'' K : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  [NormedAddCommGroup EM] [NormedSpace 𝕜 EM]
  [NormedAddCommGroup EM'] [NormedSpace 𝕜 EM']
  [NormedAddCommGroup EM''] [NormedSpace 𝕜 EM'']
  [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
  {I : ModelWithCorners 𝕜 EM H} {I' : ModelWithCorners 𝕜 EM' H'}
  {I'' : ModelWithCorners 𝕜 EM'' H''}
  [TopologicalSpace B] [ChartedSpace H B]
  [TopologicalSpace B'] [ChartedSpace H' B']
  [TopologicalSpace B''] [ChartedSpace H'' B'']
  {E : B → Type*} [∀ x, Nonempty (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [FunLike K B' B] [ContinuousMapClass K B' B] {m n : WithTop ℕ∞}

/-- **Composing with a pulled-back family of fibrewise maps.** If the families `φ b : E b → E' b`
over `B` and `ψ x : E' (f x) → U x` over `B'` induce `C^n` maps of total spaces, for a `C^n` map
`f : B' → B`, then so does the family of composites `θ x = ψ x ∘ φ (f x)`, from `f *ᵖ E` to `U`. -/
theorem contMDiff_fiberwise_comp {E' : B → Type*} [∀ x, Nonempty (E' x)]
    [∀ x, TopologicalSpace (E' x)] [TopologicalSpace (TotalSpace F' E')] [FiberBundle F' E']
    {U : B' → Type*} [∀ x, TopologicalSpace (U x)] [TopologicalSpace (TotalSpace G U)]
    [FiberBundle G U] {φ : ∀ b, E b → E' b}
    (hφ : ContMDiff (I.prod 𝓘(𝕜, F)) (I.prod 𝓘(𝕜, F')) n
      fun p : TotalSpace F E ↦ TotalSpace.mk' F' p.proj (φ p.proj p.snd))
    (f : K) (hf : ContMDiff I' I n f) {ψ : ∀ x, ((f : B' → B) *ᵖ E') x → U x}
    (hψ : ContMDiff (I'.prod 𝓘(𝕜, F')) (I'.prod 𝓘(𝕜, G)) n
      fun p : TotalSpace F' ((f : B' → B) *ᵖ E') ↦ TotalSpace.mk' G p.proj (ψ p.proj p.snd))
    {θ : ∀ x, ((f : B' → B) *ᵖ E) x → U x} (hθ : ∀ x (v : E (f x)), θ x v = ψ x (φ (f x) v)) :
    ContMDiff (I'.prod 𝓘(𝕜, F)) (I'.prod 𝓘(𝕜, G)) n
      fun p : TotalSpace F ((f : B' → B) *ᵖ E) ↦ TotalSpace.mk' G p.proj (θ p.proj p.snd) :=
  (hψ.comp (contMDiff_fiberwise φ hφ f hf)).congr fun p ↦
    congrArg (TotalSpace.mk' G p.proj) (hθ p.proj p.snd)

/-- **Composing families of fibrewise maps along two maps.** If the families `ψ y : E (g y) → V y`
over `B'` and `φ x : V (f x) → U x` over `B''` induce `C^n` maps of total spaces, for a `C^n` map
`f : B'' → B'`, then so does the family of composites `θ x = φ x ∘ ψ (f x)`, from `(g ∘ f) *ᵖ E` to
`U`. The regularity `m` of `g : B' → B` plays no role. The bundles are pulled back along the
underlying continuous maps. -/
theorem contMDiff_fiberwise_comp_comp {V : B' → Type*} [∀ x, Nonempty (V x)]
    [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F' V)] [FiberBundle F' V]
    {U : B'' → Type*} [∀ x, TopologicalSpace (U x)] [TopologicalSpace (TotalSpace G U)]
    [FiberBundle G U] (g : C^m⟮I', B'; I, B⟯) (f : C^m⟮I'', B''; I', B'⟯)
    (hf : ContMDiff I'' I' n f) {ψ : ∀ y, ((ContinuousMap.ofClass g) *ᵖ E) y → V y}
    (hψ : ContMDiff (I'.prod 𝓘(𝕜, F)) (I'.prod 𝓘(𝕜, F')) n
      fun p : TotalSpace F ((ContinuousMap.ofClass g) *ᵖ E) ↦
        TotalSpace.mk' F' p.proj (ψ p.proj p.snd))
    {φ : ∀ x, ((ContinuousMap.ofClass f) *ᵖ V) x → U x}
    (hφ : ContMDiff (I''.prod 𝓘(𝕜, F')) (I''.prod 𝓘(𝕜, G)) n
      fun p : TotalSpace F' ((ContinuousMap.ofClass f) *ᵖ V) ↦
        TotalSpace.mk' G p.proj (φ p.proj p.snd))
    {θ : ∀ x, ((ContinuousMap.ofClass (g.comp f)) *ᵖ E) x → U x}
    (hθ : ∀ x (v : E (g (f x))), θ x v = φ x (ψ (f x) v)) :
    ContMDiff (I''.prod 𝓘(𝕜, F)) (I''.prod 𝓘(𝕜, G)) n
      fun p : TotalSpace F ((ContinuousMap.ofClass (g.comp f)) *ᵖ E) ↦
        TotalSpace.mk' G p.proj (θ p.proj p.snd) :=
  have h := contMDiff_fiberwise_comp (E := (ContinuousMap.ofClass g) *ᵖ E) hψ
    (ContinuousMap.ofClass f) hf hφ (θ := fun x v ↦ φ x (ψ (f x) v)) fun _ _ ↦ rfl
  -- `compDiffeomorph` is stated for the coercions of `g`, `f` and `g ∘ f`, equal by definition to
  -- those of the underlying continuous maps.
  have hc : ContMDiff (I''.prod 𝓘(𝕜, F)) (I''.prod 𝓘(𝕜, F)) n
      fun p : TotalSpace F ((ContinuousMap.ofClass (g.comp f)) *ᵖ E) ↦
        (⟨p.proj, p.snd⟩ : TotalSpace F
          ((ContinuousMap.ofClass f) *ᵖ ((ContinuousMap.ofClass g) *ᵖ E))) :=
    (compDiffeomorph (n := n) E g f).contMDiff.congr fun p ↦ (compDiffeomorph_apply g f p).symm
  (h.comp hc).congr fun p ↦ congrArg (TotalSpace.mk' G p.proj) (hθ p.proj p.snd)

/-- If a family `φ x : (id *ᵖ E) x → U x` out of the pullback along the identity induces a `C^n` map
of total spaces, then so does the same family `ψ x : E x → U x` out of `E`. -/
theorem contMDiff_fiberwise_of_pullback_id {U : B → Type*} [∀ x, TopologicalSpace (U x)]
    [TopologicalSpace (TotalSpace G U)] [FiberBundle G U]
    {φ : ∀ x, ((ContMDiffMap.id : C^m⟮I, B; I, B⟯) *ᵖ E) x → U x}
    (hφ : ContMDiff (I.prod 𝓘(𝕜, F)) (I.prod 𝓘(𝕜, G)) n
      fun p : TotalSpace F ((ContMDiffMap.id : C^m⟮I, B; I, B⟯) *ᵖ E) ↦
        TotalSpace.mk' G p.proj (φ p.proj p.snd))
    {ψ : ∀ x, E x → U x} (hψ : ∀ x v, ψ x v = φ x v) :
    ContMDiff (I.prod 𝓘(𝕜, F)) (I.prod 𝓘(𝕜, G)) n
      fun p : TotalSpace F E ↦ TotalSpace.mk' G p.proj (ψ p.proj p.snd) :=
  -- The fibre of `id *ᵖ E` at `x` is `E x` by definition.
  have h : ContMDiff (I.prod 𝓘(𝕜, F)) (I.prod 𝓘(𝕜, F)) n
      fun p : TotalSpace F E ↦
        (⟨p.proj, p.snd⟩ : TotalSpace F ((ContMDiffMap.id : C^m⟮I, B; I, B⟯) *ᵖ E)) :=
    (idDiffeomorph (I := I) (m := m) (n := n) E).symm.contMDiff.congr fun p ↦
      (idDiffeomorph_symm_apply p).symm
  (hφ.comp h).congr fun p ↦ congrArg (TotalSpace.mk' G p.proj) (hψ p.proj p.snd)

end Bundle.Pullback
