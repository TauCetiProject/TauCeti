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
`X ≃ M × F` over `M`, as for every Lie groupoid (`TauCeti.isLieGroupoidAction_ofEquiv`). An action
of the pair groupoid on a smooth map `p` with regular value `m₀` is smooth exactly when its
trivialisation is a diffeomorphism
(`TauCeti.PairGroupoid.isLieGroupoidAction_iff_contMDiff_equivProdFiber`).

Without a base point, a smooth action on a smooth map `p : X → M` is a coherent family of
identifications of the fibres of `p`, bijections `θ m n : p⁻¹(m) ≃ p⁻¹(n)` with
`θ n k ∘ θ m n = θ m k`, for which the total map `X × M → X`, `(x, n) ↦ θ (p x) n x`, is smooth
(`TauCeti.PairGroupoid.isLieGroupoidAction_ofFiberIdentification_iff`). The total map is defined on
the whole product `X × M`, so its smoothness involves neither the fibre product on which an action
is defined nor the manifold structures of the fibres.

## Main definitions

* `TauCeti.PairGroupoid.diffeomorphProdFiber`: the smooth trivialisation `X ≃ M × p⁻¹(m₀)` of the
  anchor of a smooth action of the pair groupoid.

## Main results

* `TauCeti.PairGroupoid.isSubmersion_anchor`: the anchor of a smooth action of the pair groupoid is
  a submersion.
* `TauCeti.PairGroupoid.isLieGroupoidAction_prod`: the pair groupoid acts smoothly on `M × F → M`.
* `TauCeti.PairGroupoid.isLieGroupoidAction_iff_contMDiff_equivProdFiber`: smoothness of an action
  is smoothness of its trivialisation and of the inverse.
* `TauCeti.PairGroupoid.isLieGroupoidAction_iff_contMDiff_act`: an action of the pair groupoid on a
  smooth map `p : X → M` is smooth exactly when `(x, n) ↦ (n, p x) · x` is smooth on `X × M`.
* `TauCeti.PairGroupoid.isLieGroupoidAction_ofFiberIdentification_iff`: for smooth `p`, the action
  given by coherent identifications of the fibres is smooth exactly when their total map is.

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

/-- The smooth trivialisation is equivariant for the action of the pair groupoid on the product
`M × p⁻¹(m₀) → M`. -/
theorem isEquivariant_diffeomorphProdFiber :
    letI := IsLieGroupoidAction.fiberChartedSpace I (I.prod I)
      (isRegularValue_anchor I K p (Codiscrete.mk m₀))
    GroupoidAction.IsEquivariant p
      (fun q : M × {x : X // p x = Codiscrete.mk m₀} ↦ Codiscrete.mk q.1)
      (diffeomorphProdFiber I K p m₀) :=
  GroupoidAction.isEquivariant_equivProdFiber m₀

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
    fun h ↦ isLieGroupoidAction_of_eq I (I.prod I) hp
      -- In the trivialisation, an arrow replaces the base point by its target.
      (Φ := fun r ↦ (GroupoidAction.equivProdFiber p m₀).symm
        (r.1.right.as, (GroupoidAction.equivProdFiber p m₀ r.2).2)) ?_
      fun r ↦ GroupoidAction.act_eq_equivProdFiber_symm m₀ r.val.1 r.val.2 r.property⟩
  exact h.2.comp <| ((contMDiff_objects_iff.1 (IsLieGroupoid.contMDiff_target I (I.prod I)
    (Codiscrete M))).comp contMDiff_fst).prodMk (h.1.comp contMDiff_snd).snd

/-! ### Smoothness without a base point -/

/-- **Smoothness of an action of the pair groupoid, without a base point.** An action of the pair
groupoid of `M` on a smooth map `p : X → M` is smooth exactly when the map `(x, n) ↦ (n, p x) · x`,
which moves the point `x` to the fibre over `n`, is smooth on `X × M`. -/
theorem isLieGroupoidAction_iff_contMDiff_act {p : X → Codiscrete M}
    [GroupoidAction (Codiscrete M) p] (hp : ContMDiff K I ∞ p) :
    IsLieGroupoidAction I (I.prod I) K p ↔
      ContMDiff (K.prod I) K ∞ fun q : X × M ↦
        GroupoidAction.act (⟨p q.1, Codiscrete.mk q.2, default⟩ : Quiver.Total (Codiscrete M))
          q.1 rfl := by
  refine ⟨fun _ ↦ ?_, fun h ↦ isLieGroupoidAction_of_eq I (I.prod I) hp
    (Φ := fun r ↦ GroupoidAction.act
      (⟨p r.2, r.1.right, default⟩ : Quiver.Total (Codiscrete M)) r.2 rfl) ?_ fun r ↦ ?_⟩
  · have ha : ContMDiff (K.prod I) (I.prod I) ∞ fun q : X × M ↦
        (⟨p q.1, Codiscrete.mk q.2, default⟩ : Quiver.Total (Codiscrete M)) :=
      contMDiff_arrows_iff.2 ⟨hp.comp contMDiff_fst, contMDiff_objects_iff.2 contMDiff_snd⟩
    exact ha.groupoidAct I (I.prod I) le_rfl contMDiff_fst fun _ ↦ rfl
  · exact h.comp <| contMDiff_snd.prodMk <| (contMDiff_objects_iff.1
      (IsLieGroupoid.contMDiff_target I (I.prod I) (Codiscrete M))).comp contMDiff_fst
  · obtain ⟨⟨⟨m, n, f⟩, x⟩, h : m = p x⟩ := r
    subst h
    exact GroupoidAction.act_congr (congrArg (Quiver.Total.mk _ _) (Subsingleton.elim _ _)) rfl _ _

/-- **Smooth actions of the pair groupoid are smooth coherent identifications of the fibres.** For a
smooth map `p : X → M` and bijections `θ m n : p⁻¹(m) ≃ p⁻¹(n)` with `θ n k ∘ θ m n = θ m k`, the
corresponding action of the pair groupoid is smooth exactly when `(x, n) ↦ θ (p x) n x` is smooth on
`X × M`. -/
theorem isLieGroupoidAction_ofFiberIdentification_iff {p : X → Codiscrete M}
    (hp : ContMDiff K I ∞ p)
    (θ : ∀ m n : M, {x : X // p x = Codiscrete.mk m} ≃ {x : X // p x = Codiscrete.mk n})
    (hθ : ∀ m n k y, θ n k (θ m n y) = θ m k y) :
    letI := GroupoidAction.ofFiberIdentification θ hθ
    IsLieGroupoidAction I (I.prod I) K p ↔
      ContMDiff (K.prod I) K ∞ fun q : X × M ↦ (θ (p q.1).as q.2 ⟨q.1, rfl⟩ : X) :=
  letI := GroupoidAction.ofFiberIdentification θ hθ
  (isLieGroupoidAction_iff_contMDiff_act I K hp).trans <| contMDiff_congr fun q ↦
    GroupoidAction.act_ofFiberIdentification θ hθ ⟨p q.1, Codiscrete.mk q.2, default⟩ q.1 rfl

end TauCeti.PairGroupoid
