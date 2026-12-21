/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.FirstHomology

import Mathlib.Analysis.Convex.Contractible
import TauCeti.Algebra.Category.ModuleCat.Biproducts
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Basic
import TauCeti.AlgebraicTopology.Singular.Sphere

/-!
# The second homology of a manifold with a genus-one Heegaard splitting

Let `M` be a `3`-manifold without boundary with a Heegaard splitting into two solid tori `H₁` and
`H₂`, given by homeomorphisms `φ` and `ψ` onto `D² × S¹`, meeting in the Heegaard torus
`Σ = H₁ ∩ H₂`. Let `[α]` and `[β]` be the classes in `H₁(Σ; ℤ)` of the meridians of `φ` and `ψ`,
the attaching curves of the genus-one Heegaard diagram. Then

  `H₂(M; ℤ) ≅ ⟨[α]⟩ ⊓ ⟨[β]⟩ ⊆ H₁(Σ; ℤ)`

(`TauCeti.HeegaardSplitting.nonempty_secondHomology_linearEquiv_inf_span`). Informally, a class
of `M` goes to the class in `Σ` of its intersection with the Heegaard surface, which bounds a
multiple of the meridian disc on either side. This is the homological content of Ozsváth and
Szabó's identification of the periodic domains of a singly pointed Heegaard diagram with
`H₂(M; ℤ)`: the boundary of a periodic domain is a combination of `α` curves which is homologous
in `Σ` to a combination of `β` curves.

An isomorphism is given by the connecting map of the Mayer–Vietoris sequence
`H₂(U) ⊕ H₂(V) → H₂(M) → H₁(U ∩ V) → H₁(U) ⊕ H₁(V)`
for open thickenings `U ⊇ H₁` and `V ⊇ H₂` whose inclusions, and that of `Σ` into `U ∩ V`, are
homotopy equivalences (`TauCeti.HeegaardSplitting.exists_isOpen_homotopyEquiv_inclusion`). The
solid torus has no homology in degree two
(`TauCeti.SolidTorus.isZero_singularHomology_of_two_le`), so the connecting map is injective, and
its image is the set of classes of `Σ` vanishing in both handlebodies. The kernels of the maps
`H₁(Σ) → H₁(Hᵢ)` are spanned by the meridians
(`TauCeti.HeegaardSplitting.ker_singularHomologyMap_inclusion_inter_left`,
`TauCeti.HeegaardSplitting.ker_singularHomologyMap_inclusion_inter_right`).

Reading `[β]` in the parametrization of `Σ` by the first solid torus as the `(p, q)` curve, as for
the first homology `H₁(M; ℤ) ≅ ℤ / q` (`TauCeti.HeegaardSplitting.firstHomologyEquivZMod`):

* if `q ≠ 0`, as for the `3`-sphere and the lens spaces, then `H₂(M; ℤ) = 0`
  (`TauCeti.HeegaardSplitting.subsingleton_secondHomology`);
* if `q = 0`, as for `S¹ × S²`, then `[β]` is a nonzero multiple of `[α]` and `H₂(M; ℤ) ≅ ℤ`
  (`TauCeti.HeegaardSplitting.nonempty_secondHomology_linearEquiv_int`).

## Main results

* `TauCeti.SolidTorus.isZero_singularHomology_of_two_le`: the solid torus has no singular homology
  in degrees at least two.
* `TauCeti.HeegaardSplitting.leftMeridian_ne_zero`,
  `TauCeti.HeegaardSplitting.rightMeridian_ne_zero`: the meridian classes `[α]` and `[β]` are
  nonzero in `H₁(Σ; ℤ)`.
* `TauCeti.HeegaardSplitting.nonempty_secondHomology_linearEquiv_inf_span`:
  `H₂(M; ℤ) ≃ ⟨[α]⟩ ⊓ ⟨[β]⟩`.
* `TauCeti.HeegaardSplitting.subsingleton_secondHomology`: `H₂(M; ℤ) = 0` when `[β]` is the
  `(p, q)` curve with `q ≠ 0`.
* `TauCeti.HeegaardSplitting.nonempty_secondHomology_linearEquiv_int`: `H₂(M; ℤ) ≃ ℤ` when `[β]`
  is the `(p, 0)` curve.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Annals of Mathematics 159 (2004), Section 2.2 (periodic domains and
  `H₂(Y; ℤ)`).
* A. Hatcher, *Algebraic Topology*, Cambridge University Press (2002), Section 2.2 (the
  Mayer–Vietoris sequence).
* D. Rolfsen, *Knots and Links*, Publish or Perish (1976), Chapter 9 (genus-one Heegaard splittings
  and lens spaces).
-/

public section

noncomputable section

open CategoryTheory Limits Module Set ContinuousMap AlgebraicTopology

namespace TauCeti

namespace SolidTorus

/-- **The solid torus has no higher homology.** The solid torus `D² × S¹` has no singular homology
in degrees `k ≥ 2`, with coefficients in any object of an abelian category with coproducts: it is
homotopy equivalent to its core circle, since the disc factor is contractible. -/
theorem isZero_singularHomology_of_two_le {C : Type*} [Category C] [HasCoproducts.{0} C]
    [Abelian C] (R : C) {k : ℕ} (hk : 2 ≤ k) :
    IsZero (((singularHomologyFunctor C k).obj R).obj (TopCat.of SolidTorus)) := by
  have : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
    (convex_closedBall 0 1).contractibleSpace ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  -- `D² × S¹ ≃ₕ Unit × S¹ ≃ₜ S¹`.
  let e : SolidTorus ≃ₕ Circle :=
    ((ContractibleSpace.hequiv_unit _).some.prodCongr (.refl Circle)).trans
      (Homeomorph.punitProd Circle).toHomotopyEquiv
  exact (isZero_singularHomology_circle_of_two_le R hk).of_iso (e.singularHomologyIso R k)

end SolidTorus

namespace HeegaardSplitting

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] (s : HeegaardSplitting M) (hE : finrank ℝ E = 3)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M] in
/-- Let `S ⊆ A ⊆ U` and `S ⊆ W ⊆ U`. If the inclusion `A → U` is injective on first homology,
then a class of `S` vanishes in `U`, through `W`, exactly when it vanishes in `A`. -/
private theorem singularHomologyMap_inclusion_eq_zero_iff {S A W U : Set M} (hAU : A ⊆ U)
    (hSA : S ⊆ A) (hWU : W ⊆ U) (hSW : S ⊆ W)
    (h : Function.Injective (singularHomologyMap ℤ 1 (inclusion hAU)))
    (y : ((singularChains ℤ).obj (TopCat.of S)).homology 1) :
    singularHomologyMap ℤ 1 (inclusion hWU) (singularHomologyMap ℤ 1 (inclusion hSW) y) = 0 ↔
      singularHomologyMap ℤ 1 (inclusion hSA) y = 0 := by
  rw [← singularHomologyMap_comp,
    show (ContinuousMap.inclusion hWU).comp (ContinuousMap.inclusion hSW) =
      (ContinuousMap.inclusion hAU).comp (ContinuousMap.inclusion hSA) from rfl,
    singularHomologyMap_comp, h.eq_iff' (map_zero _)]

include hE in
/-- **The Mayer–Vietoris sequence of a Heegaard splitting in degree two.** If neither handlebody
has integral homology in degree two, the second homology of the manifold maps injectively into
the first homology of the Heegaard surface, onto the classes vanishing in both handlebodies. The
map is the Mayer–Vietoris connecting map of open thickenings of the two handlebodies. -/
private theorem exists_injective_range_eq_ker_inf_ker
    (hL : IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of s.left)))
    (hR : IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of s.right))) :
    ∃ f : ((singularChains ℤ).obj (TopCat.of M)).homology 2 →ₗ[ℤ]
        ((singularChains ℤ).obj (TopCat.of ↥(s.left ∩ s.right))).homology 1,
      Function.Injective f ∧ LinearMap.range f =
        LinearMap.ker (singularHomologyMap ℤ 1 (inclusion (inter_subset_left (s := s.left)))) ⊓
          LinearMap.ker
            (singularHomologyMap ℤ 1 (inclusion (inter_subset_right (s := s.left)))) := by
  obtain ⟨U, V, hLU, hRV, hU, hV, hUV, ⟨eU, heU⟩, ⟨eV, heV⟩, eI, heI⟩ :=
    s.exists_isOpen_homotopyEquiv_inclusion hE
  let R := ModuleCat.of ℤ ℤ
  -- The Mayer–Vietoris sequence `H₂(U) ⊞ H₂(V) → H₂(M) → H₁(U ∩ V) → H₁(U) ⊞ H₁(V)`.
  have hex₁ := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    (TopCat.mayerVietoris_exact₁ (X := TopCat.of M) R hU hV hUV 2 1)
  have hex₃ := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    (TopCat.mayerVietoris_exact₃ (X := TopCat.of M) R hU hV hUV 2 1)
  let δ : ((singularChains ℤ).obj (TopCat.of M)).homology 2 →ₗ[ℤ]
      ((singularChains ℤ).obj (TopCat.of ↥(U ∩ V))).homology 1 :=
    (TopCat.mayerVietorisδ (X := TopCat.of M) R hU hV hUV 2 1).hom
  -- The thickenings have no homology in degree two, so the connecting map is injective.
  have hUV₂ : IsZero ((TopCat.toSSet.obj (TopCat.of U)).homology R 2 ⊞
      (TopCat.toSSet.obj (TopCat.of V)).homology R 2) :=
    (biprod_isZero_iff _ _).2
      ⟨hL.of_iso (eU.singularHomologyIso R 2).symm, hR.of_iso (eV.singularHomologyIso R 2).symm⟩
  have hδ : Function.Injective δ := by
    refine (injective_iff_map_eq_zero δ).2 fun x hx ↦ ?_
    obtain ⟨y, rfl⟩ := (hex₃ x).1 hx
    rw [@Subsingleton.elim _ (ModuleCat.isZero_iff_subsingleton.1 hUV₂) y 0]
    exact map_zero _
  -- The Heegaard surface carries the first homology of `U ∩ V`, and the handlebodies that of
  -- their thickenings.
  set b := LinearEquiv.ofBijective _
    (heI ▸ eI.bijective_singularHomologyMap ℤ 1 :
      Function.Bijective (singularHomologyMap ℤ 1 (inclusion (inter_subset_inter hLU hRV))))
  have hU₁ : Function.Injective (singularHomologyMap ℤ 1 (inclusion hLU)) :=
    (heU ▸ eU.bijective_singularHomologyMap ℤ 1).1
  have hV₁ : Function.Injective (singularHomologyMap ℤ 1 (inclusion hRV)) :=
    (heV ▸ eV.bijective_singularHomologyMap ℤ 1).1
  refine ⟨b.symm.toLinearMap ∘ₗ δ, b.symm.injective.comp hδ, ?_⟩
  ext y
  have hrange : y ∈ LinearMap.range (b.symm.toLinearMap ∘ₗ δ) ↔ b y ∈ Set.range δ := by
    refine ⟨fun ⟨x, hx⟩ ↦ ⟨x, ?_⟩, fun ⟨x, hx⟩ ↦ ⟨x, ?_⟩⟩
    · rw [← hx]
      simp
    · simp [hx]
  refine hrange.trans ((hex₁ (b y)).symm.trans ?_)
  -- Exactness is stated for the second map of a `ShortComplex.mk`; name that map.
  change SSet.mayerVietorisToBiprod R
      (TopCat.toSSet.map (TopCat.ofHom (inclusion (inter_subset_left (s := U) (t := V)))))
      (TopCat.toSSet.map (TopCat.ofHom (inclusion (inter_subset_right (s := U) (t := V))))) 1
      (b y) = 0 ↔ _
  rw [TauCeti.mayerVietorisToBiprod_eq_lift]
  refine (ModuleCat.biprod_lift_apply_eq_zero_iff _ _ (b y)).trans ?_
  rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker]
  -- The singular homology functor acts on continuous maps by `singularHomologyMap`
  -- (`ContinuousMap.singularHomologyMap_eq_singularHomologyFunctor_map`), and `b` is the map
  -- induced by the inclusion of the Heegaard surface.
  refine and_congr ?_ ?_
  · change singularHomologyMap ℤ 1 (inclusion (inter_subset_left (s := U) (t := V)))
      (singularHomologyMap ℤ 1 (inclusion (inter_subset_inter hLU hRV)) y) = 0 ↔ _
    exact singularHomologyMap_inclusion_eq_zero_iff hLU inter_subset_left _ _ hU₁ y
  · change -singularHomologyMap ℤ 1 (inclusion (inter_subset_right (s := U) (t := V)))
      (singularHomologyMap ℤ 1 (inclusion (inter_subset_inter hLU hRV)) y) = 0 ↔ _
    rw [neg_eq_zero]
    exact singularHomologyMap_inclusion_eq_zero_iff hRV inter_subset_right _ _ hV₁ y

/-! ### Genus-one splittings -/

variable (φ : s.left ≃ₜ SolidTorus) (ψ : s.right ≃ₜ SolidTorus)

/-- A space homeomorphic to the solid torus has no integral homology in degree two. -/
private theorem isZero_singularHomology_two_of_homeomorph {A : Type} [TopologicalSpace A]
    (e : A ≃ₜ SolidTorus) :
    IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of A)) :=
  (SolidTorus.isZero_singularHomology_of_two_le _ le_rfl).of_iso
    (e.toHomotopyEquiv.singularHomologyIso _ 2)

/-- **The second homology of a genus-one Heegaard splitting.** For a Heegaard splitting of a
`3`-manifold `M` into two solid tori, given by homeomorphisms `φ` and `ψ` onto `D² × S¹`, the
second integral homology of `M` is isomorphic to the intersection `⟨[α]⟩ ⊓ ⟨[β]⟩` of the cyclic
subgroups of `H₁(H₁ ∩ H₂; ℤ)` spanned by the meridian classes of `φ` and `ψ`. -/
theorem nonempty_secondHomology_linearEquiv_inf_span :
    -- The submodule carries its structure as a submodule, rather than its structure as an
    -- additive group, which instance search would otherwise find first over `ℤ`.
    letI := ((ℤ ∙ s.leftMeridian hE φ) ⊓ (ℤ ∙ s.rightMeridian hE ψ)).module
    Nonempty (((singularChains ℤ).obj (TopCat.of M)).homology 2 ≃ₗ[ℤ]
      ↥((ℤ ∙ s.leftMeridian hE φ) ⊓ (ℤ ∙ s.rightMeridian hE ψ))) := by
  obtain ⟨f, hf, hr⟩ := s.exists_injective_range_eq_ker_inf_ker hE
    (isZero_singularHomology_two_of_homeomorph φ) (isZero_singularHomology_two_of_homeomorph ψ)
  rw [s.ker_singularHomologyMap_inclusion_inter_left hE φ,
    s.ker_singularHomologyMap_inclusion_inter_right hE ψ] at hr
  exact ⟨(LinearEquiv.ofInjective f hf).trans (LinearEquiv.ofEq _ _ hr)⟩

/-- The coordinates of the meridian class `[α]` in the parametrization of the Heegaard torus by
the first solid torus are `(1, 0)`. -/
private theorem circleProdFirstHomologyEquiv_leftMeridian :
    circleProdFirstHomologyEquiv (s.leftTorusHomeomorph hE φ) (s.leftMeridian hE φ) = ![1, 0] := by
  rw [leftMeridian_def, FramedBoundaryTorus.torusCurveClass_eq_singularHomologyMap,
    circleProdFirstHomologyEquiv_singularHomologyMap_torusClass]

/-- **The meridian `[α]` is nonzero.** The class in `H₁(H₁ ∩ H₂; ℤ)` of the meridian of the first
solid torus of a genus-one Heegaard splitting is nonzero: in the parametrization of the Heegaard
torus by that solid torus it is the `(1, 0)` curve. -/
theorem leftMeridian_ne_zero : s.leftMeridian hE φ ≠ 0 := by
  intro h
  have := s.circleProdFirstHomologyEquiv_leftMeridian hE φ
  rw [h, map_zero] at this
  exact one_ne_zero (congrFun this 0).symm

/-- **The meridian `[β]` is nonzero.** The class in `H₁(H₁ ∩ H₂; ℤ)` of the meridian of the second
solid torus of a genus-one Heegaard splitting is nonzero: in the parametrization of the Heegaard
torus by that solid torus it is the `(1, 0)` curve. -/
theorem rightMeridian_ne_zero : s.rightMeridian hE ψ ≠ 0 := by
  intro h
  have := circleProdFirstHomologyEquiv_singularHomologyMap_torusClass
    (s.rightTorusHomeomorph hE ψ) 1 0
  rw [← FramedBoundaryTorus.torusCurveClass_eq_singularHomologyMap, ← rightMeridian_def, h,
    map_zero] at this
  exact one_ne_zero (congrFun this 0).symm

/-- **A genus-one splitting with `q ≠ 0` has no second homology.** For a Heegaard splitting of a
`3`-manifold `M` into two solid tori, given by homeomorphisms `φ` and `ψ` onto `D² × S¹`, suppose
that the meridian `[β]` of `ψ` is homologous in the Heegaard surface to the curve winding `p` times
along the meridian and `q ≠ 0` times along the longitude of `φ`. Then `H₂(M; ℤ) = 0`, as for the
`3`-sphere and the lens spaces. -/
theorem subsingleton_secondHomology {p q : ℤ}
    (h : s.rightMeridian hE ψ =
      FramedBoundaryTorus.torusCurveClass (s.leftTorusHomeomorph hE φ) p q) (hq : q ≠ 0) :
    Subsingleton (((singularChains ℤ).obj (TopCat.of M)).homology 2) := by
  have hβ : circleProdFirstHomologyEquiv (s.leftTorusHomeomorph hE φ) (s.rightMeridian hE ψ) =
      ![p, q] := by
    rw [h, FramedBoundaryTorus.torusCurveClass_eq_singularHomologyMap,
      circleProdFirstHomologyEquiv_singularHomologyMap_torusClass]
  have hinf : (ℤ ∙ s.leftMeridian hE φ) ⊓ (ℤ ∙ s.rightMeridian hE ψ) = ⊥ := by
    refine eq_bot_iff.2 fun v hv ↦ ?_
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hv.1
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 hv.2
    -- The longitude coordinates of `b • [β] = a • [α]` are `b q = 0`.
    have hcoord :=
      congrFun (congrArg (circleProdFirstHomologyEquiv (s.leftTorusHomeomorph hE φ)) hb) 1
    simp only [map_smul, hβ, s.circleProdFirstHomologyEquiv_leftMeridian hE φ, Pi.smul_apply,
      Matrix.cons_val_one, Matrix.cons_val_zero, smul_eq_mul, mul_zero, mul_eq_zero, hq,
      or_false] at hcoord
    rw [Submodule.mem_bot]
    apply (circleProdFirstHomologyEquiv (s.leftTorusHomeomorph hE φ)).injective
    rw [← hb, map_zero, LinearEquiv.map_smul, hcoord, zero_smul]
  have : Subsingleton ↥((ℤ ∙ s.leftMeridian hE φ) ⊓ (ℤ ∙ s.rightMeridian hE ψ)) := by
    rw [hinf]
    infer_instance
  obtain ⟨e⟩ := s.nonempty_secondHomology_linearEquiv_inf_span hE φ ψ
  exact e.injective.subsingleton

/-- If `[β]` is the `(p, 0)` curve, then it is `p` times `[α]`, so the intersection
`⟨[α]⟩ ⊓ ⟨[β]⟩` is `⟨[β]⟩`. -/
private theorem inf_span_eq_span_rightMeridian {p : ℤ}
    (h : s.rightMeridian hE ψ =
      FramedBoundaryTorus.torusCurveClass (s.leftTorusHomeomorph hE φ) p 0) :
    (ℤ ∙ s.leftMeridian hE φ) ⊓ (ℤ ∙ s.rightMeridian hE ψ) = ℤ ∙ s.rightMeridian hE ψ := by
  refine inf_eq_right.2 ((Submodule.span_singleton_le_iff_mem _ _).2
    (Submodule.mem_span_singleton.2 ⟨p, ?_⟩))
  apply (circleProdFirstHomologyEquiv (s.leftTorusHomeomorph hE φ)).injective
  rw [LinearEquiv.map_smul, s.circleProdFirstHomologyEquiv_leftMeridian hE φ, h,
    FramedBoundaryTorus.torusCurveClass_eq_singularHomologyMap,
    circleProdFirstHomologyEquiv_singularHomologyMap_torusClass]
  ext i
  fin_cases i <;> simp

/-- **A genus-one splitting with `q = 0` has second homology `ℤ`.** For a Heegaard splitting of a
`3`-manifold `M` into two solid tori, given by homeomorphisms `φ` and `ψ` onto `D² × S¹`, suppose
that the meridian `[β]` of `ψ` is homologous in the Heegaard surface to `p` times the meridian `[α]`
of `φ`, the `(p, 0)` curve. Then `H₂(M; ℤ) ≃ ℤ`, as for `S¹ × S²`: the intersection
`⟨[α]⟩ ⊓ ⟨[β]⟩` is the cyclic group spanned by the nonzero class `[β]`. -/
theorem nonempty_secondHomology_linearEquiv_int {p : ℤ}
    (h : s.rightMeridian hE ψ =
      FramedBoundaryTorus.torusCurveClass (s.leftTorusHomeomorph hE φ) p 0) :
    Nonempty (((singularChains ℤ).obj (TopCat.of M)).homology 2 ≃ₗ[ℤ] ℤ) := by
  have : Module.Free ℤ (((singularChains ℤ).obj (TopCat.of ↥(s.left ∩ s.right))).homology 1) :=
    Module.Free.of_equiv (circleProdFirstHomologyEquiv (s.leftTorusHomeomorph hE φ)).symm
  obtain ⟨e⟩ := s.nonempty_secondHomology_linearEquiv_inf_span hE φ ψ
  exact ⟨e.trans <| (LinearEquiv.ofEq _ _ (s.inf_span_eq_span_rightMeridian hE φ ψ h)).trans
    (LinearEquiv.toSpanNonzeroSingleton ℤ _ _ (s.rightMeridian_ne_zero hE ψ)).symm⟩

end HeegaardSplitting

end TauCeti
