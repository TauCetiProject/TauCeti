/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Equivariant
public import TauCeti.Geometry.Manifold.FiberBundle.Pullback.Coherence
public import TauCeti.Geometry.Manifold.FiberBundle.Pullback.Map
public import TauCeti.Topology.FiberBundle.Trivialization

/-!
# Pullbacks of smooth principal-bundle isomorphisms

A fibrewise equivariant equivalence with smooth forward map induces a diffeomorphism of the
pullback total spaces along a smooth map. In particular, a principal-bundle isomorphism restricts
to an open subset by pulling back along the smooth inclusion `Subtype.val`.

The projection and lift equations characterize the pulled-back diffeomorphism. The construction
preserves identity, composition and inverse of isomorphisms and commutes with the canonical
comparisons for identity and composite base maps.

Mathlib's pullback charts use a nonemptiness instance for each fibre of the original bundle.
These instances are derived locally from the nonempty structure group, so the public construction
requires no additional fibre nonemptiness assumptions.
-/

public section

open Bundle MulOpposite TauCeti.ManifoldTotalSpace
open scoped Manifold ContDiff

namespace TauCeti.PrincipalBundle

variable {n : ℕ∞ω} {𝕜 B B' G : Type*} [NontriviallyNormedField 𝕜]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EB' : Type*} [NormedAddCommGroup EB'] [NormedSpace 𝕜 EB']
  {HB' : Type*} [TopologicalSpace HB'] {IB' : ModelWithCorners 𝕜 EB' HB'}
  [TopologicalSpace B'] [ChartedSpace HB' B']
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace 𝕜 EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners 𝕜 EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P Q : B → Type*}
  [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)] [FiberBundle G P]
  [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [TopologicalSpace (TotalSpace G Q)] [∀ b, TopologicalSpace (Q b)] [FiberBundle G Q]
  [∀ b, MulAction Gᵐᵒᵖ (Q b)] [PrincipalBundle G Q]

variable [LieGroup IG n G] (e : ∀ b, P b ≃ Q b)
  (he : ∀ b (g : G) (p : P b), e b (op g • p) = op g • e b p)
  (f : C^n⟮IB', B'; IB, B⟯)
  (hf : ContMDiff (IB.prod IG) (IB.prod IG) n
    (fiberwiseMap (F := G) (F' := G) fun b ↦ e b))

/-- Pull back a smooth fibrewise equivariant equivalence to a diffeomorphism of charted total
spaces. Smoothness of the inverse follows from equivariance. -/
noncomputable def pullbackDiffeomorphOfEquivariant :
    letI (b : B) := nonempty_fiber_of_nonempty G P b
    letI (b : B) := nonempty_fiber_of_nonempty G Q b
    Diffeomorph (IB'.prod IG) (IB'.prod IG)
      (ManifoldTotalSpace G ((f : B' → B) *ᵖ P))
      (ManifoldTotalSpace G ((f : B' → B) *ᵖ Q)) n := by
  letI (b : B) := nonempty_fiber_of_nonempty G P b
  letI (b : B) := nonempty_fiber_of_nonempty G Q b
  exact diffeomorphOfEquivariant G (P := (f : B' → B) *ᵖ P) (Q := (f : B' → B) *ᵖ Q)
    (fun b ↦ e (f b)) (fun b g p ↦ he (f b) g p)
    (contMDiff_fiberwiseMap_pullback f f.contMDiff hf)

/-- The pullback construction is the generic equivariant diffeomorphism for the pulled-back
fibre equivalences. -/
theorem pullbackDiffeomorphOfEquivariant_eq :
    letI (b : B) := nonempty_fiber_of_nonempty G P b
    letI (b : B) := nonempty_fiber_of_nonempty G Q b
    pullbackDiffeomorphOfEquivariant e he f hf =
      diffeomorphOfEquivariant G (P := (f : B' → B) *ᵖ P) (Q := (f : B' → B) *ᵖ Q)
        (fun b ↦ e (f b)) (fun b g p ↦ he (f b) g p)
        (contMDiff_fiberwiseMap_pullback f f.contMDiff hf) := by
  rfl

/-- The pulled-back diffeomorphism uses the original equivalence at the image base point. -/
@[simp]
theorem pullbackDiffeomorphOfEquivariant_apply
    (p : TotalSpace G ((f : B' → B) *ᵖ P)) :
    pullbackDiffeomorphOfEquivariant e he f hf (homeomorph G ((f : B' → B) *ᵖ P) p) =
      homeomorph G ((f : B' → B) *ᵖ Q) ⟨p.proj, e (f p.proj) p.snd⟩ := by
  let (b : B) := nonempty_fiber_of_nonempty G P b
  let (b : B) := nonempty_fiber_of_nonempty G Q b
  rw [pullbackDiffeomorphOfEquivariant_eq]
  exact diffeomorphOfEquivariant_apply _ _ _ p

/-- The inverse pulled-back diffeomorphism uses the original inverse in each fibre. -/
@[simp]
theorem pullbackDiffeomorphOfEquivariant_symm_apply
    (q : TotalSpace G ((f : B' → B) *ᵖ Q)) :
    letI (b : B) := nonempty_fiber_of_nonempty G P b
    letI (b : B) := nonempty_fiber_of_nonempty G Q b
    (pullbackDiffeomorphOfEquivariant e he f hf).symm
        (homeomorph G ((f : B' → B) *ᵖ Q) q) =
      homeomorph G ((f : B' → B) *ᵖ P) ⟨q.proj, (e (f q.proj)).symm q.snd⟩ := by
  let (b : B) := nonempty_fiber_of_nonempty G P b
  let (b : B) := nonempty_fiber_of_nonempty G Q b
  rw [pullbackDiffeomorphOfEquivariant_eq]
  exact diffeomorphOfEquivariant_symm_apply _ _ _ q

/-- The pulled-back diffeomorphism preserves the base point. -/
@[simp]
theorem pullbackDiffeomorphOfEquivariant_proj
    (x : ManifoldTotalSpace G ((f : B' → B) *ᵖ P)) :
    ((homeomorph G ((f : B' → B) *ᵖ Q)).symm
      (pullbackDiffeomorphOfEquivariant e he f hf x)).proj =
        ((homeomorph G ((f : B' → B) *ᵖ P)).symm x).proj := by
  let (b : B) := nonempty_fiber_of_nonempty G P b
  let (b : B) := nonempty_fiber_of_nonempty G Q b
  rw [pullbackDiffeomorphOfEquivariant_eq]
  exact diffeomorphOfEquivariant_proj _ _ _ x

/-- The inverse pulled-back diffeomorphism preserves the base point. -/
@[simp]
theorem pullbackDiffeomorphOfEquivariant_symm_proj
    (y : ManifoldTotalSpace G ((f : B' → B) *ᵖ Q)) :
    letI (b : B) := nonempty_fiber_of_nonempty G P b
    letI (b : B) := nonempty_fiber_of_nonempty G Q b
    ((homeomorph G ((f : B' → B) *ᵖ P)).symm
      ((pullbackDiffeomorphOfEquivariant e he f hf).symm y)).proj =
        ((homeomorph G ((f : B' → B) *ᵖ Q)).symm y).proj := by
  let (b : B) := nonempty_fiber_of_nonempty G P b
  let (b : B) := nonempty_fiber_of_nonempty G Q b
  rw [pullbackDiffeomorphOfEquivariant_eq]
  exact diffeomorphOfEquivariant_symm_proj _ _ _ y

/-- The pulled-back diffeomorphism intertwines the right action. -/
theorem pullbackDiffeomorphOfEquivariant_op_smul (g : G)
    (x : ManifoldTotalSpace G ((f : B' → B) *ᵖ P)) :
    pullbackDiffeomorphOfEquivariant e he f hf (op g • x) =
      op g • pullbackDiffeomorphOfEquivariant e he f hf x := by
  let (b : B) := nonempty_fiber_of_nonempty G P b
  let (b : B) := nonempty_fiber_of_nonempty G Q b
  rw [pullbackDiffeomorphOfEquivariant_eq]
  exact diffeomorphOfEquivariant_op_smul _ _ _ g x

/-- The inverse pulled-back diffeomorphism intertwines the right action. -/
theorem pullbackDiffeomorphOfEquivariant_symm_op_smul (g : G)
    (y : ManifoldTotalSpace G ((f : B' → B) *ᵖ Q)) :
    letI (b : B) := nonempty_fiber_of_nonempty G P b
    letI (b : B) := nonempty_fiber_of_nonempty G Q b
    (pullbackDiffeomorphOfEquivariant e he f hf).symm (op g • y) =
      op g • (pullbackDiffeomorphOfEquivariant e he f hf).symm y := by
  let (b : B) := nonempty_fiber_of_nonempty G P b
  let (b : B) := nonempty_fiber_of_nonempty G Q b
  exact Function.Semiconj.inverse_left
    (pullbackDiffeomorphOfEquivariant_op_smul e he f hf g)
    (pullbackDiffeomorphOfEquivariant e he f hf).symm_apply_apply
    (pullbackDiffeomorphOfEquivariant e he f hf).apply_symm_apply y

/-- Lifting after the pulled-back isomorphism agrees with the original isomorphism after lifting.
Both lifts are read in their original total spaces. -/
theorem lift_comp_pullbackDiffeomorphOfEquivariant (x : ManifoldTotalSpace G ((f : B' → B) *ᵖ P)) :
    homeomorph G Q (Pullback.lift f ((homeomorph G ((f : B' → B) *ᵖ Q)).symm
      (pullbackDiffeomorphOfEquivariant e he f hf x))) =
      diffeomorphOfEquivariant G e he hf
        (homeomorph G P (Pullback.lift f
          ((homeomorph G ((f : B' → B) *ᵖ P)).symm x))) := by
  let (b : B) := nonempty_fiber_of_nonempty G P b
  let (b : B) := nonempty_fiber_of_nonempty G Q b
  rw [pullbackDiffeomorphOfEquivariant_eq]
  erw [coe_diffeomorphOfEquivariant, coe_diffeomorphOfEquivariant]
  exact lift_comp_fiberwiseMap_pullback (F := G) (F' := G) (f : B' → B) (fun b ↦ e b) x

/-- Pullback commutes with inverse, using the smooth inverse provided by equivariance. -/
theorem pullbackDiffeomorphOfEquivariant_symm :
    letI (b : B) := nonempty_fiber_of_nonempty G P b
    letI (b : B) := nonempty_fiber_of_nonempty G Q b
    pullbackDiffeomorphOfEquivariant (fun b ↦ (e b).symm)
      (fun b g q ↦ Function.Semiconj.inverse_left (f := e b) (he b g)
        (e b).symm_apply_apply (e b).apply_symm_apply q) f
      (contMDiff_symm_of_equivariant e he hf) =
      (pullbackDiffeomorphOfEquivariant e he f hf).symm := by
  let (b : B) := nonempty_fiber_of_nonempty G P b
  let (b : B) := nonempty_fiber_of_nonempty G Q b
  rw [pullbackDiffeomorphOfEquivariant_eq, pullbackDiffeomorphOfEquivariant_eq]
  exact diffeomorphOfEquivariant_symm (P := (f : B' → B) *ᵖ P)
    (Q := (f : B' → B) *ᵖ Q) _ _ _

/-- Pulling back identity fibre equivalences gives the identity diffeomorphism. -/
@[simp]
theorem pullbackDiffeomorphOfEquivariant_refl :
    letI (b : B) := nonempty_fiber_of_nonempty G P b
    pullbackDiffeomorphOfEquivariant (IB := IB) (IG := IG)
      (fun b ↦ _root_.Equiv.refl (P b)) (fun _ _ _ ↦ rfl) f
      contMDiff_fiberwiseMap_refl =
        Diffeomorph.refl (IB'.prod IG) (ManifoldTotalSpace G ((f : B' → B) *ᵖ P)) n := by
  let (b : B) := nonempty_fiber_of_nonempty G P b
  erw [pullbackDiffeomorphOfEquivariant_eq]
  exact diffeomorphOfEquivariant_refl

variable {R : B → Type*}
  [TopologicalSpace (TotalSpace G R)] [∀ b, TopologicalSpace (R b)] [FiberBundle G R]
  [∀ b, MulAction Gᵐᵒᵖ (R b)] [PrincipalBundle G R]

/-- Pullback commutes with composition of smooth principal-bundle isomorphisms. -/
theorem pullbackDiffeomorphOfEquivariant_trans (e' : ∀ b, Q b ≃ R b)
    (he' : ∀ b (g : G) (q : Q b), e' b (op g • q) = op g • e' b q)
    (hf' : ContMDiff (IB.prod IG) (IB.prod IG) n
      (fiberwiseMap (F := G) (F' := G) fun b ↦ e' b)) :
    letI (b : B) := nonempty_fiber_of_nonempty G P b
    letI (b : B) := nonempty_fiber_of_nonempty G Q b
    letI (b : B) := nonempty_fiber_of_nonempty G R b
    pullbackDiffeomorphOfEquivariant (fun b ↦ (e b).trans (e' b))
      (fun b g p ↦ by simp only [_root_.Equiv.trans_apply, he, he']) f
      (by simpa only [_root_.Equiv.coe_trans] using hf'.fiberwiseMap_comp hf) =
      (pullbackDiffeomorphOfEquivariant e he f hf).trans
        (pullbackDiffeomorphOfEquivariant e' he' f hf') := by
  let (b : B) := nonempty_fiber_of_nonempty G P b
  let (b : B) := nonempty_fiber_of_nonempty G Q b
  let (b : B) := nonempty_fiber_of_nonempty G R b
  rw [pullbackDiffeomorphOfEquivariant_eq, pullbackDiffeomorphOfEquivariant_eq,
    pullbackDiffeomorphOfEquivariant_eq]
  exact diffeomorphOfEquivariant_trans (P := (f : B' → B) *ᵖ P)
    (Q := (f : B' → B) *ᵖ Q) (R := (f : B' → B) *ᵖ R) _ _ _ _ _ _

/-- Projection and lift compatibility characterize the underlying function of the pulled-back
diffeomorphism among all maps of charted total spaces. -/
theorem pullbackDiffeomorphOfEquivariant_unique
    (d : ManifoldTotalSpace G ((f : B' → B) *ᵖ P) →
      ManifoldTotalSpace G ((f : B' → B) *ᵖ Q))
    (hproj : ∀ x, ((homeomorph G ((f : B' → B) *ᵖ Q)).symm (d x)).proj =
      ((homeomorph G ((f : B' → B) *ᵖ P)).symm x).proj)
    (hlift : ∀ x, homeomorph G Q (Pullback.lift f
      ((homeomorph G ((f : B' → B) *ᵖ Q)).symm (d x))) =
      diffeomorphOfEquivariant G e he hf
        (homeomorph G P (Pullback.lift f
          ((homeomorph G ((f : B' → B) *ᵖ P)).symm x)))) :
    d = ⇑(pullbackDiffeomorphOfEquivariant e he f hf) := by
  let (b : B) := nonempty_fiber_of_nonempty G P b
  let (b : B) := nonempty_fiber_of_nonempty G Q b
  funext x
  apply (homeomorph G ((f : B' → B) *ᵖ Q)).symm.injective
  apply Pullback.totalSpace_ext
  · exact (hproj x).trans (pullbackDiffeomorphOfEquivariant_proj e he f hf x).symm
  · apply (homeomorph G Q).injective
    exact (hlift x).trans (lift_comp_pullbackDiffeomorphOfEquivariant e he f hf x).symm

/-- Pullback along the identity commutes with the canonical identity comparisons. -/
theorem pullbackDiffeomorphOfEquivariant_id :
    letI (b : B) := nonempty_fiber_of_nonempty G P b
    letI (b : B) := nonempty_fiber_of_nonempty G Q b
    (pullbackDiffeomorphOfEquivariant e he (ContMDiffMap.id : C^n⟮IB, B; IB, B⟯) hf).trans
        (idDiffeomorph (n := n) (F := G) (E := Q) IB IG) =
      (idDiffeomorph (n := n) (F := G) (E := P) IB IG).trans
        (diffeomorphOfEquivariant G e he hf) := by
  let (b : B) := nonempty_fiber_of_nonempty G P b
  let (b : B) := nonempty_fiber_of_nonempty G Q b
  apply Diffeomorph.coeFn_injective
  erw [Diffeomorph.coe_trans
    (pullbackDiffeomorphOfEquivariant e he ContMDiffMap.id hf)
    (idDiffeomorph (n := n) (F := G) (E := Q) IB IG),
    Diffeomorph.coe_trans (idDiffeomorph (n := n) (F := G) (E := P) IB IG)
      (diffeomorphOfEquivariant G e he hf)]
  funext x
  simp only [Function.comp_apply]
  obtain ⟨p, rfl⟩ := (homeomorph G ((ContinuousMap.id B : B → B) *ᵖ P)).surjective x
  -- The smooth and continuous identities induce the same fibre at each base point.
  let q : TotalSpace G ((ContinuousMap.id B : B → B) *ᵖ Q) := ⟨p.proj, e p.proj p.snd⟩
  have hPullback := pullbackDiffeomorphOfEquivariant_apply e he ContMDiffMap.id hf p
  have hP := idDiffeomorph_homeomorph (n := n) (IB := IB) (IF := IG) p
  have hQ := idDiffeomorph_homeomorph (n := n) (IB := IB) (IF := IG) q
  have hOriginal := diffeomorphOfEquivariant_apply e he hf ⟨p.proj, p.snd⟩
  exact ((congrArg _ hPullback).trans hQ).trans
    (((congrArg _ hP).trans hOriginal).symm)

variable {B'' EB'' HB'' : Type*} [NormedAddCommGroup EB''] [NormedSpace 𝕜 EB'']
  [TopologicalSpace HB''] {IB'' : ModelWithCorners 𝕜 EB'' HB''}
  [TopologicalSpace B''] [ChartedSpace HB'' B'']

/-- Pullback along a composite commutes with the canonical composition comparisons. -/
theorem pullbackDiffeomorphOfEquivariant_comp (g : C^n⟮IB'', B''; IB', B'⟯) :
    letI (b : B) := nonempty_fiber_of_nonempty G P b
    letI (b : B) := nonempty_fiber_of_nonempty G Q b
    (pullbackDiffeomorphOfEquivariant e he (f.comp g) hf).trans
        (compDiffeomorph (n := n) (F := G) (E := Q) IB'' IG
          ⟨f, f.contMDiff.continuous⟩ ⟨g, g.contMDiff.continuous⟩) =
      (compDiffeomorph (n := n) (F := G) (E := P) IB'' IG
          ⟨f, f.contMDiff.continuous⟩ ⟨g, g.contMDiff.continuous⟩).trans
        (pullbackDiffeomorphOfEquivariant (P := (f : B' → B) *ᵖ P) (Q := (f : B' → B) *ᵖ Q)
          (fun b ↦ e (f b)) (fun b a p ↦ he (f b) a p) g
          (contMDiff_fiberwiseMap_pullback f f.contMDiff hf)) := by
  let (b : B) := nonempty_fiber_of_nonempty G P b
  let (b : B) := nonempty_fiber_of_nonempty G Q b
  apply Diffeomorph.coeFn_injective
  erw [Diffeomorph.coe_trans
    (pullbackDiffeomorphOfEquivariant e he (f.comp g) hf)
    (compDiffeomorph (n := n) (F := G) (E := Q) IB'' IG
      ⟨f, f.contMDiff.continuous⟩ ⟨g, g.contMDiff.continuous⟩),
    Diffeomorph.coe_trans
      (compDiffeomorph (n := n) (F := G) (E := P) IB'' IG
        ⟨f, f.contMDiff.continuous⟩ ⟨g, g.contMDiff.continuous⟩)
      (pullbackDiffeomorphOfEquivariant (P := (f : B' → B) *ᵖ P)
        (Q := (f : B' → B) *ᵖ Q) (fun b ↦ e (f b)) (fun b a p ↦ he (f b) a p) g
        (contMDiff_fiberwiseMap_pullback f f.contMDiff hf))]
  funext x
  simp only [Function.comp_apply]
  -- Both composites evaluate to `f (g x)`, so the comparison and pullback use the same fibres.
  let fC : C(B', B) := ⟨f, f.contMDiff.continuous⟩
  let gC : C(B'', B') := ⟨g, g.contMDiff.continuous⟩
  obtain ⟨p, rfl⟩ := (homeomorph G ((fC.comp gC : B'' → B) *ᵖ P)).surjective x
  let q : TotalSpace G ((fC.comp gC : B'' → B) *ᵖ Q) :=
    ⟨p.proj, e (f (g p.proj)) p.snd⟩
  have hPullback := pullbackDiffeomorphOfEquivariant_apply e he (f.comp g) hf p
  have hP := compDiffeomorph_homeomorph (n := n) (IB'' := IB'') (IF := IG) fC gC p
  have hQ := compDiffeomorph_homeomorph (n := n) (IB'' := IB'') (IF := IG) fC gC q
  have hSuccessive := pullbackDiffeomorphOfEquivariant_apply
    (P := (f : B' → B) *ᵖ P) (Q := (f : B' → B) *ᵖ Q)
    (fun b ↦ e (f b)) (fun b a p ↦ he (f b) a p) g
    (contMDiff_fiberwiseMap_pullback f f.contMDiff hf) ⟨p.proj, p.snd⟩
  exact ((congrArg _ hPullback).trans hQ).trans
    (((congrArg _ hP).trans hSuccessive).symm)

end TauCeti.PrincipalBundle
