/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.FirstHomology

import TauCeti.Algebra.Category.ModuleCat.Biproducts
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Basic
import TauCeti.LowDimTopology.Handlebody.HigherHomology

/-!
# The second homology of a manifold with a Heegaard splitting

Let `M` be a `3`-manifold without boundary with a Heegaard splitting of genus `g` into two
handlebodies `H₁` and `H₂` meeting in the Heegaard surface `Σ = H₁ ∩ H₂`, and let `Kᵢ` be the
kernel of the map `H₁(Σ; ℤ) → H₁(Hᵢ; ℤ)` induced by the inclusion. Then

  `H₂(M; ℤ) ≅ K₁ ⊓ K₂ ⊆ H₁(Σ; ℤ)`

(`TauCeti.HeegaardSplitting.nonempty_homology_two_linearEquiv_ker_inf_ker`), through an injective
map `H₂(M; ℤ) → H₁(Σ; ℤ)` with that range
(`TauCeti.HeegaardSplitting.exists_injective_range_eq_ker_inf_ker`). Informally, a class of `M`
goes to the class in `Σ` of its intersection with the Heegaard surface, which bounds in either
handlebody. This is the homological content of Ozsváth and Szabó's identification of the periodic
domains of a singly pointed Heegaard diagram with `H₂(M; ℤ)`: the boundary of a periodic domain is
a combination of `α` curves which is homologous in `Σ` to a combination of `β` curves, and these
curves bound compression discs in `H₁` and in `H₂`. Together with the first homology
`H₁(M; ℤ) ≅ H₁(Σ; ℤ) ⧸ (K₁ ⊔ K₂)` (`TauCeti.HeegaardSplitting.firstHomologyEquiv`), this reads the
homology of `M` in degrees one and two off the two kernels.

An isomorphism is given by the connecting map of the Mayer–Vietoris sequence
`H₂(U) ⊕ H₂(V) → H₂(M) → H₁(U ∩ V) → H₁(U) ⊕ H₁(V)`
for open thickenings `U ⊇ H₁` and `V ⊇ H₂` whose inclusions, and that of `Σ` into `U ∩ V`, are
homotopy equivalences (`TauCeti.HeegaardSplitting.exists_isOpen_homotopyEquiv_inclusion`). A
handlebody has no homology in degree two (`TauCeti.isZero_singularHomology_handlebody`), so neither
do the thickenings, and the connecting map is injective with image the classes of `Σ` vanishing in
both thickenings, which are those vanishing in both handlebodies.

**Genus one.** When the two handlebodies are solid tori, given by homeomorphisms `φ` and `ψ` onto
`D² × S¹`, the kernels are spanned by the classes `[α]` and `[β]` of the meridians of `φ` and
`ψ`, the attaching curves of the genus-one Heegaard diagram
(`TauCeti.HeegaardSplitting.ker_singularHomologyMap_inclusion_inter_left`,
`TauCeti.HeegaardSplitting.ker_singularHomologyMap_inclusion_inter_right`), so
`H₂(M; ℤ) ≅ ⟨[α]⟩ ⊓ ⟨[β]⟩` (`TauCeti.HeegaardSplitting.nonempty_homology_two_linearEquiv_inf_span`).
Reading `[β]` in the parametrization of `Σ` by the first solid torus as the `(p, q)` curve, as for
the first homology `H₁(M; ℤ) ≅ ℤ / q` (`TauCeti.HeegaardSplitting.firstHomologyEquivZMod`):

* if `q ≠ 0`, as for the `3`-sphere and the lens spaces, then `H₂(M; ℤ) = 0`
  (`TauCeti.HeegaardSplitting.subsingleton_homology_two_of_ne_zero`);
* if `q = 0`, as for `S¹ × S²`, then `[β]` is a nonzero multiple of `[α]` and `H₂(M; ℤ) ≅ ℤ`
  (`TauCeti.HeegaardSplitting.nonempty_homology_two_linearEquiv_int_of_eq_zero`), using that
  `[β]` is nonzero (`TauCeti.HeegaardSplitting.rightMeridian_ne_zero`).

## Main results

* `TauCeti.HeegaardSplitting.exists_injective_range_eq_ker_inf_ker`: in any genus, `H₂(M; ℤ)`
  maps injectively onto the classes of `Σ` vanishing in both handlebodies.
* `TauCeti.HeegaardSplitting.nonempty_homology_two_linearEquiv_ker_inf_ker`: in any genus,
  `H₂(M; ℤ) ≃ K₁ ⊓ K₂`.
* `TauCeti.HeegaardSplitting.exists_injective_range_eq_inf_span`: for a genus-one splitting,
  `H₂(M; ℤ)` maps injectively onto `⟨[α]⟩ ⊓ ⟨[β]⟩`.
* `TauCeti.HeegaardSplitting.nonempty_homology_two_linearEquiv_inf_span`:
  `H₂(M; ℤ) ≃ ⟨[α]⟩ ⊓ ⟨[β]⟩`.
* `TauCeti.HeegaardSplitting.subsingleton_homology_two_of_ne_zero`: `H₂(M; ℤ) = 0` when `[β]`
  is the `(p, q)` curve with `q ≠ 0`.
* `TauCeti.HeegaardSplitting.nonempty_homology_two_linearEquiv_int_of_eq_zero`:
  `H₂(M; ℤ) ≃ ℤ` when `[β]` is the `(p, q)` curve with `q = 0`.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §2.4, Proposition 2.15 (periodic
  domains and `H₂(Y; ℤ)`).
* A. Hatcher, *Algebraic Topology*, Cambridge University Press (2002), Section 2.2 (the
  Mayer–Vietoris sequence).
* D. Rolfsen, *Knots and Links*, Publish or Perish (1976), Chapter 9 (genus-one Heegaard splittings
  and lens spaces).
-/

public section

noncomputable section

open CategoryTheory Limits Module Set ContinuousMap AlgebraicTopology

namespace TauCeti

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
  rw [← singularHomologyMap_comp, ContinuousMap.inclusion_comp_inclusion,
    ← ContinuousMap.inclusion_comp_inclusion hAU hSA, singularHomologyMap_comp,
    h.eq_iff' (map_zero _)]

include hE in
/-- **The Mayer–Vietoris sequence of a Heegaard splitting in degree two.** For a Heegaard splitting
of a `3`-manifold of any genus, the second integral homology of the manifold maps injectively into
the first homology of the Heegaard surface, onto the classes vanishing in both handlebodies. The
map is obtained in the proof from the Mayer–Vietoris connecting map of open thickenings of the two
handlebodies. -/
theorem exists_injective_range_eq_ker_inf_ker :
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
  -- The handlebodies, hence their thickenings, have no homology in degree two, so the connecting
  -- map is injective.
  have hUV₂ : IsZero ((TopCat.toSSet.obj (TopCat.of U)).homology R 2 ⊞
      (TopCat.toSSet.obj (TopCat.of V)).homology R 2) :=
    (biprod_isZero_iff _ _).2
      ⟨(isZero_singularHomology_handlebody R le_rfl).of_iso ((eU.symm.trans
          s.nonempty_homeomorph_left.some.toHomotopyEquiv).singularHomologyIso R 2),
        (isZero_singularHomology_handlebody R le_rfl).of_iso ((eV.symm.trans
          s.nonempty_homeomorph_right.some.toHomotopyEquiv).singularHomologyIso R 2)⟩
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
  rw [LinearMap.range_comp, Submodule.mem_map_equiv, LinearEquiv.symm_symm, LinearMap.mem_range]
  refine (hex₁ (b y)).symm.trans ?_
  -- Exactness is stated for the second map of a `ShortComplex.mk`; name that map.
  change SSet.mayerVietorisToBiprod R
      (TopCat.toSSet.map (TopCat.ofHom (inclusion (inter_subset_left (s := U) (t := V)))))
      (TopCat.toSSet.map (TopCat.ofHom (inclusion (inter_subset_right (s := U) (t := V))))) 1
      (b y) = 0 ↔ _
  rw [TauCeti.mayerVietorisToBiprod_eq_lift]
  refine (ModuleCat.biprod_lift_apply_eq_zero_iff _ _ (b y)).trans ?_
  rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker]
  -- Each component is a functor map, which
  -- `ContinuousMap.singularHomologyMap_eq_singularHomologyFunctor_map` identifies with
  -- `singularHomologyMap`. Rewriting with that lemma finds no match: the maps act on the `SSet`
  -- homology objects of the Mayer–Vietoris sequence, which are the `singularChains` homology of
  -- the statement only up to unfolding. So `change` states the `singularHomologyMap` form.
  refine and_congr ?_ ?_
  · simp only [R, b, LinearEquiv.ofBijective_apply]
    change singularHomologyMap ℤ 1 (inclusion (inter_subset_left (s := U) (t := V)))
        (singularHomologyMap ℤ 1 (inclusion (inter_subset_inter hLU hRV)) y) = 0 ↔ _
    exact singularHomologyMap_inclusion_eq_zero_iff hLU inter_subset_left _ _ hU₁ y
  · simp only [R, b, LinearEquiv.ofBijective_apply]
    change -singularHomologyMap ℤ 1 (inclusion (inter_subset_right (s := U) (t := V)))
        (singularHomologyMap ℤ 1 (inclusion (inter_subset_inter hLU hRV)) y) = 0 ↔ _
    exact neg_eq_zero.trans
      (singularHomologyMap_inclusion_eq_zero_iff hRV inter_subset_right _ _ hV₁ y)

include hE in
/-- **The second homology of a Heegaard splitting.** For a Heegaard splitting of a `3`-manifold
`M` of any genus, the second integral homology of `M` is isomorphic to the group `K₁ ⊓ K₂` of
classes of the Heegaard surface `H₁ ∩ H₂` vanishing in both handlebodies, where `Kᵢ` is the kernel
of the map `H₁(H₁ ∩ H₂; ℤ) → H₁(Hᵢ; ℤ)` induced by the inclusion. -/
theorem nonempty_homology_two_linearEquiv_ker_inf_ker :
    Nonempty (((singularChains ℤ).obj (TopCat.of M)).homology 2 ≃ₗ[ℤ]
      ↥(LinearMap.ker (singularHomologyMap ℤ 1
          (inclusion (inter_subset_left (s := s.left) (t := s.right)))) ⊓
        LinearMap.ker (singularHomologyMap ℤ 1
          (inclusion (inter_subset_right (s := s.left) (t := s.right)))))) := by
  obtain ⟨f, hf, hr⟩ := s.exists_injective_range_eq_ker_inf_ker hE
  rw [← hr]
  -- Over `ℤ`, instance search gives the range its module structure as an additive group, not the
  -- submodule structure produced by `LinearEquiv.ofInjective`, so compose with the submodule
  -- structure and pass through `≃+`.
  let := (LinearMap.range f).module
  exact ⟨(LinearEquiv.ofInjective f hf).toAddEquiv.toIntLinearEquiv⟩

/-! ### Genus-one splittings -/

variable (φ : s.left ≃ₜ SolidTorus) (ψ : s.right ≃ₜ SolidTorus)

/-- **The second homology of a genus-one Heegaard splitting embeds in the Heegaard torus.** For a
Heegaard splitting of a `3`-manifold `M` into two solid tori, given by homeomorphisms `φ` and `ψ`
onto `D² × S¹`, there is an injective linear map `H₂(M; ℤ) → H₁(H₁ ∩ H₂; ℤ)`, obtained in the
proof from the Mayer–Vietoris connecting map of open thickenings of the two solid tori, whose
range is the intersection `⟨[α]⟩ ⊓ ⟨[β]⟩` of the cyclic subgroups spanned by the meridian classes
of `φ` and `ψ`. -/
theorem exists_injective_range_eq_inf_span :
    ∃ f : ((singularChains ℤ).obj (TopCat.of M)).homology 2 →ₗ[ℤ]
        ((singularChains ℤ).obj (TopCat.of ↥(s.left ∩ s.right))).homology 1,
      Function.Injective f ∧
        LinearMap.range f = (ℤ ∙ s.leftMeridian hE φ) ⊓ (ℤ ∙ s.rightMeridian hE ψ) := by
  rw [← s.ker_singularHomologyMap_inclusion_inter_left hE φ,
    ← s.ker_singularHomologyMap_inclusion_inter_right hE ψ]
  exact s.exists_injective_range_eq_ker_inf_ker hE

/-- **The second homology of a genus-one Heegaard splitting.** For a Heegaard splitting of a
`3`-manifold `M` into two solid tori, given by homeomorphisms `φ` and `ψ` onto `D² × S¹`, the
second integral homology of `M` is isomorphic to the intersection `⟨[α]⟩ ⊓ ⟨[β]⟩` of the cyclic
subgroups of `H₁(H₁ ∩ H₂; ℤ)` spanned by the meridian classes of `φ` and `ψ`. -/
theorem nonempty_homology_two_linearEquiv_inf_span :
    Nonempty (((singularChains ℤ).obj (TopCat.of M)).homology 2 ≃ₗ[ℤ]
      ↥((ℤ ∙ s.leftMeridian hE φ) ⊓ (ℤ ∙ s.rightMeridian hE ψ))) := by
  rw [← s.ker_singularHomologyMap_inclusion_inter_left hE φ,
    ← s.ker_singularHomologyMap_inclusion_inter_right hE ψ]
  exact s.nonempty_homology_two_linearEquiv_ker_inf_ker hE

/-- **A genus-one splitting with `q ≠ 0` has no second homology.** For a Heegaard splitting of a
`3`-manifold `M` into two solid tori, given by homeomorphisms `φ` and `ψ` onto `D² × S¹`, suppose
that the meridian `[β]` of `ψ` is homologous in the Heegaard surface to the curve winding `p` times
along the meridian and `q ≠ 0` times along the longitude of `φ`. Then `H₂(M; ℤ) = 0`, as for the
`3`-sphere and the lens spaces. -/
theorem subsingleton_homology_two_of_ne_zero {p q : ℤ}
    (h : s.rightMeridian hE ψ =
      FramedBoundaryTorus.torusCurveClass (s.leftTorusHomeomorph hE φ) p q) (hq : q ≠ 0) :
    Subsingleton (((singularChains ℤ).obj (TopCat.of M)).homology 2) := by
  have hβ : circleProdFirstHomologyEquiv (s.leftTorusHomeomorph hE φ) (s.rightMeridian hE ψ) =
      ![p, q] := by
    rw [h, FramedBoundaryTorus.circleProdFirstHomologyEquiv_torusCurveClass]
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
  obtain ⟨e⟩ := s.nonempty_homology_two_linearEquiv_inf_span hE φ ψ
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
    FramedBoundaryTorus.circleProdFirstHomologyEquiv_torusCurveClass]
  ext i
  fin_cases i <;> simp

/-- **A genus-one splitting with `q = 0` has second homology `ℤ`.** For a Heegaard splitting of a
`3`-manifold `M` into two solid tori, given by homeomorphisms `φ` and `ψ` onto `D² × S¹`, suppose
that the meridian `[β]` of `ψ` is homologous in the Heegaard surface to the `(p, q)` curve of `φ`
with `q = 0`, that is, to `p` times the meridian `[α]`. Then `H₂(M; ℤ) ≃ ℤ`, as for `S¹ × S²`:
the intersection `⟨[α]⟩ ⊓ ⟨[β]⟩` is the cyclic group spanned by the nonzero class `[β]`. -/
theorem nonempty_homology_two_linearEquiv_int_of_eq_zero {p q : ℤ}
    (h : s.rightMeridian hE ψ =
      FramedBoundaryTorus.torusCurveClass (s.leftTorusHomeomorph hE φ) p q) (hq : q = 0) :
    Nonempty (((singularChains ℤ).obj (TopCat.of M)).homology 2 ≃ₗ[ℤ] ℤ) := by
  subst hq
  have : Module.Free ℤ (((singularChains ℤ).obj (TopCat.of ↥(s.left ∩ s.right))).homology 1) :=
    Module.Free.of_equiv (circleProdFirstHomologyEquiv (s.leftTorusHomeomorph hE φ)).symm
  obtain ⟨f, hf, hr⟩ := s.exists_injective_range_eq_inf_span hE φ ψ
  exact ⟨(LinearEquiv.ofInjective f hf).trans <|
    (LinearEquiv.ofEq _ _ (hr.trans (s.inf_span_eq_span_rightMeridian hE φ ψ h))).trans
    (LinearEquiv.toSpanNonzeroSingleton ℤ _ _ (s.rightMeridian_ne_zero hE ψ)).symm⟩

end HeegaardSplitting

end TauCeti
