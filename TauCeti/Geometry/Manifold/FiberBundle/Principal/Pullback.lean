/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Classification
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

The class of the transition cocycle of the pullback bundle in nonabelian Čech `H¹` is the pullback
of the class of the transition cocycle of the original bundle, restricted to any refinement of the
inverse-image cover (`TauCeti.NonabelianCechH1.mk_coordChange_pullback`): the transition functions
of pulled-back trivializations are those of the original ones composed with the map
(`Bundle.Trivialization.coordChange_pullback`), and the class does not depend on the chosen
trivializations.

Mathlib's pullback charts use a nonemptiness instance for each fibre of the original bundle.
These instances are derived locally from the nonempty structure group, so the public construction
requires no additional fibre nonemptiness assumptions. The witnesses name the structure group
explicitly because the goal `Nonempty (P b)` leaves it undetermined.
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
  -- The generic coercion equation matches the pulled-back fibre maps at default transparency.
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
  -- Matching the identity equivariance proof requires unfolding the identity equivalence.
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
  apply Diffeomorph.ext
  intro x
  obtain ⟨p, rfl⟩ := (homeomorph G ((ContinuousMap.id B : B → B) *ᵖ P)).surjective x
  -- Expose both composites as applications so the comparison equations can match.
  change idDiffeomorph (n := n) (F := G) (E := Q) IB IG _ =
    diffeomorphOfEquivariant G e he hf _
  simp only [Equiv.toFun_as_coe, Diffeomorph.coe_toEquiv]
  -- The smooth and continuous identities give definitionally equal pullback fibres.
  erw [pullbackDiffeomorphOfEquivariant_apply, idDiffeomorph_homeomorph,
    idDiffeomorph_homeomorph, diffeomorphOfEquivariant_apply]
  rfl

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
  apply Diffeomorph.ext
  intro x
  let fC : C(B', B) := ⟨f, f.contMDiff.continuous⟩
  let gC : C(B'', B') := ⟨g, g.contMDiff.continuous⟩
  obtain ⟨p, rfl⟩ := (homeomorph G ((fC.comp gC : B'' → B) *ᵖ P)).surjective x
  -- Expose both composites as applications so the comparison equations can match.
  change compDiffeomorph (n := n) (F := G) (E := Q) IB'' IG fC gC _ =
    pullbackDiffeomorphOfEquivariant (P := (f : B' → B) *ᵖ P)
      (Q := (f : B' → B) *ᵖ Q) (IG := IG) (fun b ↦ e (f b)) _ g _ _
  simp only [Equiv.toFun_as_coe, Diffeomorph.coe_toEquiv]
  -- Smooth and continuous composition give definitionally equal pullback fibres.
  erw [pullbackDiffeomorphOfEquivariant_apply, compDiffeomorph_homeomorph,
    compDiffeomorph_homeomorph, pullbackDiffeomorphOfEquivariant_apply]
  rfl

end TauCeti.PrincipalBundle

/-! ### Transition cocycles of pullbacks -/

namespace TauCeti.NonabelianCechH1

variable {n : ℕ∞ω} {𝕜 B B' G ι κ : Type*} [NontriviallyNormedField 𝕜]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EB' : Type*} [NormedAddCommGroup EB'] [NormedSpace 𝕜 EB']
  {HB' : Type*} [TopologicalSpace HB'] {IB' : ModelWithCorners 𝕜 EB' HB'}
  [TopologicalSpace B'] [ChartedSpace HB' B']
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace 𝕜 EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners 𝕜 EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG n G]
  {P : B → Type*}
  [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)] [FiberBundle G P]
  [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] [ContMDiffFiberBundle n G P IB IG]

/-- **The transition class of a pulled-back principal bundle is the pulled-back class.** Let `e i`
be trivializations of the atlas of a `C^n` principal bundle `P` over the members `U i` of a cover
of `B`, and `f : B' → B` a `C^n` map. Let `e' k` be trivializations of the atlas of the pullback
`f *ᵖ P` over the members `V k` of a cover of `B'` refining the inverse-image cover `f⁻¹(U i)`
along `V k ⊆ f⁻¹(U (τ k))`. Then the class of the transition cocycle of `e'` in the nonabelian
Čech `H¹` of `V` is obtained from the class of the transition cocycle of `e` by pulling back along
`f` and refining along `τ`. The fibre bundle structure of `f *ᵖ P`, which the atlas refers to,
uses the nonemptiness of the fibres of `P`, derived from the structure group
(`TauCeti.nonempty_fiber_of_nonempty`). -/
theorem mk_coordChange_pullback (f : C^n⟮IB', B'; IB, B⟯) {U : ι → Set B}
    (e : ι → Trivialization G (π G P)) [∀ i, MemTrivializationAtlas (e i)]
    (he : ∀ i, U i ⊆ (e i).baseSet) {V : κ → Set B'}
    (e' : κ → Trivialization G (π G ((f : B' → B) *ᵖ P)))
    (he' : ∀ k, V k ⊆ (e' k).baseSet) (τ : κ → ι) (hτ : ∀ k, V k ⊆ f ⁻¹' U (τ k)) :
    letI (b : B) := nonempty_fiber_of_nonempty G P b
    ∀ [∀ k, MemTrivializationAtlas (e' k)],
    mk (fun k l x ↦ (e' k).coordChange (e' l) x 1)
        (isContMDiffGroupCocycle_coordChange IB' IG n e' he') =
      refine τ hτ (comap f.contMDiff (mk (fun i j b ↦ (e i).coordChange (e j) b 1)
        (isContMDiffGroupCocycle_coordChange IB IG n e he))) := by
  let (b : B) := nonempty_fiber_of_nonempty G P b
  intro _
  have (k : κ) : MemTrivializationAtlas ((e (τ k)).pullback f) := ⟨⟨e (τ k), inferInstance, rfl⟩⟩
  rw [comap_mk, refine_mk]
  -- Compare with the pullbacks of the trivializations `e (τ k)`, whose transition functions are
  -- those of `e` composed with `f`.
  refine (mk_coordChange_eq_mk_coordChange e' he' (fun k ↦ (e (τ k)).pullback f)
    (fun k ↦ (hτ k).trans (Set.preimage_mono (he (τ k))))).trans
      (mk_eq_mk_iff.2 (.of_eqOn fun k l x hx ↦ ?_))
  exact (e (τ k)).coordChange_pullback (e (τ l)) f (he (τ k) (hτ k hx.1)) 1

end TauCeti.NonabelianCechH1
