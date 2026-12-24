/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Groupoid.Action.Codiscrete
public import TauCeti.Geometry.Manifold.Groupoid.Action
import TauCeti.Geometry.Manifold.Submersion.Split

/-!
# Smooth actions of the pair groupoid are smooth trivialisations

Let `M` be a Hausdorff second-countable smooth manifold, with pair groupoid
`CategoryTheory.Codiscrete M`, and let the pair groupoid act smoothly on `p : X → M`
(`TauCeti.IsLieGroupoidAction`). The anchor `p` is then a submersion
(`TauCeti.PairGroupoid.isSubmersion_anchor`): through every point `x` passes the smooth section
`m ↦ (m, p x) · x` of `p`, where `(n, m)` is the arrow from `m` to `n`. So no hypothesis on `p` is
needed for its fibres to be manifolds.

For a point `m₀ : M` the bijection `x ↦ (p x, (m₀, p x) · x)` of
`TauCeti.GroupoidAction.equivProdFiber` is a diffeomorphism `X ≃ M × p⁻¹(m₀)` over `M`, with inverse
`(m, y) ↦ (m, m₀) · y` (`TauCeti.PairGroupoid.diffeomorphProdFiber`). In particular `p` is a
globally trivial smooth fibre bundle.

Conversely, the action of the pair groupoid on `M × F → M` is smooth
(`TauCeti.PairGroupoid.isLieGroupoidAction_prod`), and so is its transport along a diffeomorphism
`X ≃ M × F` over `M` (`TauCeti.PairGroupoid.isLieGroupoidAction_ofDiffeomorph_prod`). An action of
the pair groupoid on a smooth map `p` with regular value `m₀` is smooth exactly when its
trivialisation is a diffeomorphism
(`TauCeti.PairGroupoid.isLieGroupoidAction_iff_contMDiff_equivProdFiber`).

## Main definitions

* `TauCeti.PairGroupoid.diffeomorphProdFiber`: the smooth trivialisation `X ≃ M × p⁻¹(m₀)` of the
  anchor of a smooth action of the pair groupoid.

## Main results

* `TauCeti.PairGroupoid.isSubmersion_anchor`: the anchor of a smooth action of the pair groupoid is
  a submersion.
* `TauCeti.PairGroupoid.isLieGroupoidAction_prod`: the pair groupoid acts smoothly on `M × F → M`.
* `TauCeti.PairGroupoid.isLieGroupoidAction_ofDiffeomorph_prod`: a smooth trivialisation of `p`
  gives a smooth action of the pair groupoid.
* `TauCeti.PairGroupoid.isLieGroupoidAction_iff_contMDiff_equivProdFiber`: smoothness of an action
  is smoothness of its trivialisation and of the inverse.

## References

* K. C. H. Mackenzie, *General Theory of Lie Groupoids and Lie Algebroids*, London Math. Soc.
  Lecture Note Ser. 213, Cambridge University Press (2005), Section 1.6 (groupoid actions).
-/

public section

noncomputable section

open CategoryTheory Module
open scoped Manifold ContDiff

namespace TauCeti.PairGroupoid

variable {E H EX HX : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX] [TopologicalSpace HX]
  (K : ModelWithCorners ℝ EX HX) [K.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SecondCountableTopology M]
  {X : Type*} [TopologicalSpace X] [ChartedSpace HX X] [IsManifold K ∞ X]

/-! ### The anchor is a submersion -/

section Anchor

variable (p : X → Codiscrete M) [GroupoidAction (Codiscrete M) p]
  [IsLieGroupoidAction I (I.prod I) K p]

/-- **The anchor of a smooth action of the pair groupoid is a submersion**: through every point `x`
passes the smooth section `m ↦ (m, p x) · x`. -/
theorem isSubmersion_anchor : Manifold.IsSubmersion K I ∞ p := by
  have hp := IsLieGroupoidAction.contMDiff_anchor (I := I) (J := I.prod I) (K := K) (p := p)
  refine (hp.isSubmersionOfComplement_of_surjective_mfderiv (by simp) fun x ↦ ?_).isSubmersion
  let s : Codiscrete M → X := fun m ↦ GroupoidAction.act ⟨p x, m, default⟩ x rfl
  have ha : ContMDiff I (I.prod I) ∞ fun m ↦
      (⟨p x, m, default⟩ : Quiver.Total (Codiscrete M)) :=
    contMDiff_arrows_iff.2 ⟨contMDiff_const, contMDiff_id⟩
  have hs : ContMDiff I K ∞ s :=
    ha.groupoidAct I (I.prod I) le_rfl contMDiff_const fun _ ↦ rfl
  have hsx : s (p x) = x := GroupoidAction.act_unit x
  have hreg : IsRegularPoint K I p (s (p x)) :=
    isRegularPoint_of_comp_eventuallyEq_id ((hp _).mdifferentiableAt (by simp))
      ((hs _).mdifferentiableAt (by simp))
      (.of_forall fun m ↦ GroupoidAction.p_act ⟨p x, m, default⟩ x rfl)
  rwa [hsx, isRegularPoint_iff] at hreg

/-- Every point of `M` is a regular value of the anchor of a smooth action of the pair groupoid. -/
theorem isRegularValue_anchor (m : Codiscrete M) : IsRegularValue K I p m :=
  (isSubmersion_anchor I K p).isRegularValue (by simp) m

end Anchor

/-! ### The smooth trivialisation -/

section Trivialization

variable (p : X → Codiscrete M) [GroupoidAction (Codiscrete M) p]
  [IsLieGroupoidAction I (I.prod I) K p] (m₀ : M)

/-- The trivialisation `x ↦ (p x, (m₀, p x) · x)` of a smooth action is smooth. -/
theorem contMDiff_equivProdFiber :
    letI := IsLieGroupoidAction.fiberChartedSpace I (I.prod I)
      (isRegularValue_anchor I K p (Codiscrete.mk m₀))
    ContMDiff K (I.prod 𝓘(ℝ, Fin (finrank ℝ EX - finrank ℝ E) → ℝ)) ∞
      (GroupoidAction.equivProdFiber p m₀) := by
  have hm₀ := isRegularValue_anchor I K p (Codiscrete.mk m₀)
  let := IsLieGroupoidAction.fiberChartedSpace I (I.prod I) hm₀
  have hp := IsLieGroupoidAction.contMDiff_anchor (I := I) (J := I.prod I) (K := K) (p := p)
  have hemb := IsLieGroupoidAction.isSmoothEmbedding_coe_fiber I (I.prod I) hm₀
  refine (contMDiff_prod_iff _).2 ⟨(contMDiff_objects_iff.1 hp).congr fun x ↦
    GroupoidAction.equivProdFiber_apply_fst m₀ x, hemb.contMDiff_iff_comp.2 ?_⟩
  have ha : ContMDiff K (I.prod I) ∞ fun x ↦
      (⟨p x, Codiscrete.mk m₀, default⟩ : Quiver.Total (Codiscrete M)) :=
    contMDiff_arrows_iff.2 ⟨hp, contMDiff_const⟩
  exact (ha.groupoidAct I (I.prod I) le_rfl contMDiff_id fun _ ↦ rfl).congr fun x ↦
    GroupoidAction.coe_equivProdFiber_apply_snd m₀ x

/-- The inverse `(m, y) ↦ (m, m₀) · y` of the trivialisation of a smooth action is smooth. -/
theorem contMDiff_equivProdFiber_symm :
    letI := IsLieGroupoidAction.fiberChartedSpace I (I.prod I)
      (isRegularValue_anchor I K p (Codiscrete.mk m₀))
    ContMDiff (I.prod 𝓘(ℝ, Fin (finrank ℝ EX - finrank ℝ E) → ℝ)) K ∞
      (GroupoidAction.equivProdFiber p m₀).symm := by
  have hm₀ := isRegularValue_anchor I K p (Codiscrete.mk m₀)
  let := IsLieGroupoidAction.fiberChartedSpace I (I.prod I) hm₀
  have hemb := IsLieGroupoidAction.isSmoothEmbedding_coe_fiber I (I.prod I) hm₀
  have ha : ContMDiff (I.prod 𝓘(ℝ, Fin (finrank ℝ EX - finrank ℝ E) → ℝ)) (I.prod I) ∞
      fun q : M × {x : X // p x = Codiscrete.mk m₀} ↦
        (⟨Codiscrete.mk m₀, Codiscrete.mk q.1, default⟩ : Quiver.Total (Codiscrete M)) :=
    contMDiff_arrows_iff.2 ⟨contMDiff_const, contMDiff_objects_iff.2 contMDiff_fst⟩
  exact (ha.groupoidAct I (I.prod I) le_rfl (hemb.contMDiff.comp contMDiff_snd)
    fun q ↦ q.2.property.symm).congr fun q ↦ GroupoidAction.equivProdFiber_symm_apply m₀ q

/-- **A smooth action of the pair groupoid is a global smooth trivialisation.** For a smooth action
of the pair groupoid of `M` on `p : X → M` and a point `m₀ : M`, the diffeomorphism
`x ↦ (p x, (m₀, p x) · x)` from `X` onto `M × p⁻¹(m₀)` over `M`, with inverse
`(m, y) ↦ (m, m₀) · y`. The fibre `p⁻¹(m₀)` carries its regular-fibre manifold structure. -/
def diffeomorphProdFiber :
    letI := IsLieGroupoidAction.fiberChartedSpace I (I.prod I)
      (isRegularValue_anchor I K p (Codiscrete.mk m₀))
    X ≃ₘ^∞⟮K, I.prod 𝓘(ℝ, Fin (finrank ℝ EX - finrank ℝ E) → ℝ)⟯
      (M × {x : X // p x = Codiscrete.mk m₀}) :=
  letI := IsLieGroupoidAction.fiberChartedSpace I (I.prod I)
    (isRegularValue_anchor I K p (Codiscrete.mk m₀))
  { toEquiv := GroupoidAction.equivProdFiber p m₀
    contMDiff_toFun := contMDiff_equivProdFiber I K p m₀
    contMDiff_invFun := contMDiff_equivProdFiber_symm I K p m₀ }

@[simp]
theorem diffeomorphProdFiber_apply (x : X) :
    letI := IsLieGroupoidAction.fiberChartedSpace I (I.prod I)
      (isRegularValue_anchor I K p (Codiscrete.mk m₀))
    diffeomorphProdFiber I K p m₀ x = GroupoidAction.equivProdFiber p m₀ x :=
  (rfl)

@[simp]
theorem diffeomorphProdFiber_symm_apply (q : M × {x : X // p x = Codiscrete.mk m₀}) :
    letI := IsLieGroupoidAction.fiberChartedSpace I (I.prod I)
      (isRegularValue_anchor I K p (Codiscrete.mk m₀))
    (diffeomorphProdFiber I K p m₀).symm q = (GroupoidAction.equivProdFiber p m₀).symm q :=
  (rfl)

end Trivialization

/-! ### Smooth actions from smooth trivialisations -/

section Product

variable {EF HF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
  [TopologicalSpace HF] (IF : ModelWithCorners ℝ EF HF) [IF.Boundaryless]
  {F : Type*} [TopologicalSpace F] [ChartedSpace HF F] [IsManifold IF ∞ F]

/-- **The pair groupoid acts smoothly on a product.** The action `(n, m) · (m, f) = (n, f)` of the
pair groupoid of `M` on the first projection `M × F → M` is smooth. -/
instance isLieGroupoidAction_prod :
    IsLieGroupoidAction I (I.prod I) (I.prod IF) (fun q : M × F ↦ Codiscrete.mk q.1) :=
  isLieGroupoidAction_of_eq I (I.prod I) (contMDiff_objects_iff.2 contMDiff_fst)
    (Φ := fun r ↦ (r.1.right.as, r.2.2))
    ((contMDiff_objects_iff.1 ((IsLieGroupoid.contMDiff_target I (I.prod I) (Codiscrete M)).comp
      contMDiff_fst)).prodMk (contMDiff_snd.comp contMDiff_snd))
    fun r ↦ GroupoidAction.act_codiscreteProd r.val.1 r.val.2 r.property

omit [FiniteDimensional ℝ EF] [IF.Boundaryless] [IsManifold IF ∞ F] in
/-- **A smooth trivialisation gives a smooth action of the pair groupoid.** For a diffeomorphism
`e : X → M × F` over `M`, the action of the pair groupoid of `M` on `p : X → M` in which an arrow
with target `n` sends `x` to `e⁻¹ (n, (e x).2)` is smooth. -/
theorem isLieGroupoidAction_ofDiffeomorph_prod {p : X → Codiscrete M}
    (e : X ≃ₘ^∞⟮K, I.prod IF⟯ (M × F)) (he : ∀ x, Codiscrete.mk (e x).1 = p x) :
    letI := GroupoidAction.ofEquiv (p := fun q : M × F ↦ Codiscrete.mk q.1) e.toEquiv he
    IsLieGroupoidAction I (I.prod I) K p := by
  let := GroupoidAction.ofEquiv (p := fun q : M × F ↦ Codiscrete.mk q.1) e.toEquiv he
  have hp : ContMDiff K I ∞ p :=
    (contMDiff_objects_iff.2 (contMDiff_fst.comp e.contMDiff)).congr fun x ↦ (he x).symm
  refine isLieGroupoidAction_of_eq I (I.prod I) hp
    (Φ := fun r ↦ e.symm (r.1.right.as, (e r.2).2)) ?_ fun r ↦ ?_
  · exact e.symm.contMDiff.comp <| ((contMDiff_objects_iff.1
      (IsLieGroupoid.contMDiff_target I (I.prod I) (Codiscrete M))).comp contMDiff_fst).prodMk
        (contMDiff_snd.comp (e.contMDiff.comp contMDiff_snd))
  · exact (GroupoidAction.act_ofEquiv e.toEquiv he r.val.1 r.val.2 r.property).trans
      (congrArg e.symm (GroupoidAction.act_codiscreteProd _ _ _))

end Product

/-- **An action of the pair groupoid is smooth exactly when its trivialisation is a
diffeomorphism.** Here `p` is a smooth map with regular value `m₀`, so that the fibre `p⁻¹(m₀)`
carries its regular-fibre manifold structure; for a smooth action every value of `p` is regular
(`TauCeti.PairGroupoid.isRegularValue_anchor`). -/
theorem isLieGroupoidAction_iff_contMDiff_equivProdFiber {p : X → Codiscrete M}
    [GroupoidAction (Codiscrete M) p] {m₀ : M} (hp : ContMDiff K I ∞ p)
    (hm₀ : IsRegularValue K I p (Codiscrete.mk m₀)) :
    letI := regularFiberChartedSpace (m := ∞) (by simp) hp BoundarylessManifold.isInteriorPoint hm₀
    IsLieGroupoidAction I (I.prod I) K p ↔
      ContMDiff K (I.prod 𝓘(ℝ, Fin (finrank ℝ EX - finrank ℝ E) → ℝ)) ∞
          (GroupoidAction.equivProdFiber p m₀) ∧
        ContMDiff (I.prod 𝓘(ℝ, Fin (finrank ℝ EX - finrank ℝ E) → ℝ)) K ∞
          (GroupoidAction.equivProdFiber p m₀).symm := by
  let := regularFiberChartedSpace (m := ∞) (by simp) hp BoundarylessManifold.isInteriorPoint hm₀
  refine ⟨fun _ ↦ ⟨contMDiff_equivProdFiber I K p m₀, contMDiff_equivProdFiber_symm I K p m₀⟩,
    fun h ↦ ⟨hp, ?_⟩⟩
  let := IsLieGroupoid.actionDomainChartedSpace I (I.prod I) hp
  have hemb := (IsLieGroupoid.isSmoothEmbedding_coe_actionDomain I (I.prod I) hp).contMDiff
  -- In the trivialisation, an arrow replaces the base point by its target.
  exact (h.2.comp ((contMDiff_objects_iff.1 ((IsLieGroupoid.contMDiff_target I (I.prod I)
    (Codiscrete M)).comp hemb.fst)).prodMk (h.1.comp hemb.snd).snd)).congr
      fun r ↦ GroupoidAction.act_eq_equivProdFiber_symm m₀ r.val.1 r.val.2 r.property

end TauCeti.PairGroupoid
