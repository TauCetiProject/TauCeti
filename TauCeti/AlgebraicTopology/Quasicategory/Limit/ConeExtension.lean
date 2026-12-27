/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.Slice
public import TauCeti.AlgebraicTopology.SimplicialSet.Join.Prism
public import TauCeti.AlgebraicTopology.SimplicialSet.Join.Pushout
import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.Fiberwise
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.DeformationRetract
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.TrivialFibration
import TauCeti.CategoryTheory.Subfunctor.Basic
import TauCeti.CategoryTheory.Subfunctor.Image
import TauCeti.CategoryTheory.Subfunctor.Pushout
import TauCeti.Order.SupClosed
import TauCeti.CategoryTheory.MorphismProperty.LiftingProperty
import TauCeti.CategoryTheory.Idempotents.FiniteFamily

/-!
# Extending families of cones

Let `C` be a quasicategory. This file gives two criteria for extending a map `K' ⋆ P ⟶ C` along a
monomorphism `K' ⟶ K`, and one for extending a map to a prism on a join.

For the first one, the extension is prescribed on `K ⋆ D`, where `D` is a subcomplex of `P` such
that the restriction `C_{/q} ⟶ C_{/q|D}` is a trivial fibration. We show that this holds for the
following subcomplexes. Let `t : P ⟶ Q` be a trivial fibration, and `r j` a finite nonempty family
of idempotents of `P` over `Q`, indexed by a linear order, with `r l ≫ r j ≫ r l = r l ≫ r j` for
`j < l`. Then `D` may be the union of the images of the `r j`. Indeed, every intersection of such
images is a retract of `P` over `Q`, so that its inclusion is left anodyne, and the union is treated
by descent.

For the second one, the restriction of `∂Δ[n + 1] ⋆ P ⟶ C` to the last vertex is the pullback of a
limit cone over `Q` along a trivial fibration `P ⟶ Q`.

For the third one, let `n` and `m` be natural numbers that are not both zero. A map to `C` from the
union of `(∂Δ[n] ⋆ K) × Δ[m]` and `(Δ[n] ⋆ K) × ∂Δ[m]` extends to `(Δ[n] ⋆ K) × Δ[m]` as soon as its
restriction to the corner `({n} ⋆ K) × {m}` is a limit cone. The prism is filtered by
`SSet.join.prism.stage`. Every piece but the last is attached along the pushout-join of a
monomorphism with the left anodyne inclusion `K × Λ[j, 0] ⟶ K × Δ[j]`, so the attaching inclusion
is inner anodyne. The last piece is attached along `(∂(Δ[n] × Δ[m])) ⋆ (K × Δ[0])`. Extending
across it is a lifting problem in the slice over `K × Δ[0]`. Every new simplex of `Δ[n] × Δ[m]`
ends at the corner `(n, m)`, where the cone is terminal.

## Main results

* `SSet.slice.rlp_map_comp`, `SSet.slice.rlp_map_of_comp_left`,
  `SSet.slice.rlp_map_of_comp_right`: two out of three for the maps of diagrams along which the
  restriction of cones is a trivial fibration. The lemmas `SSet.coslice.rlp_map_comp`,
  `SSet.coslice.rlp_map_of_comp_left` and `SSet.coslice.rlp_map_of_comp_right` are the versions for
  cocones.
* `SSet.slice.rlp_map_of_retraction_over`: the restriction of cones to a retract of `P` over the
  base of a trivial fibration is a trivial fibration.
* `SSet.slice.rlp_map_ι_sup`: if the restrictions of cones to `V`, `W` and `V ⊓ W` are trivial
  fibrations, then so is the restriction to `V ⊔ W`.
* `SSet.slice.rlp_map_ι_iSup_range`: restriction of cones to a union of images of idempotents over
  the base of a trivial fibration is a trivial fibration.
* `SSet.slice.exists_map_comp_eq_of_rlp`: extension of a map relative to a subcomplex for which the
  restriction of cones is a trivial fibration.
* `SSet.slice.IsLimit.exists_map_boundary_ι_comp_eq`: extension of a map from `∂Δ[n + 1] ⋆ P` to
  `Δ[n + 1] ⋆ P`, from a limit cone at the last vertex.
* `SSet.join.prism.exists_extension_stage_succ`: extension of a map across a piece of the prism
  filtration other than the last.
* `SSet.slice.IsLimit.exists_extension_unionProd`: extension of a map to the prism
  `(Δ[n] ⋆ K) × Δ[m]`, from a limit cone at the last corner.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 2.1.2.1 and Lemma 4.3.2.13.
-/

public section

universe u

open CategoryTheory Limits MorphismProperty Simplicial HomotopicalAlgebra

namespace SSet

open modelCategoryQuillen

variable {P Q C : SSet.{u}} [Quasicategory C]

namespace slice

/-- Let `t : P ⟶ Q` be a trivial fibration, and `j : U ⟶ P` a map with a retraction `r` such that
the idempotent `r ≫ j` lies over `Q`. For a diagram `p : P ⟶ C` in a quasicategory, the restriction
of cones along `j` is a trivial fibration. -/
lemma rlp_map_of_retraction_over {U : SSet.{u}} {t : P ⟶ Q} (ht : (monomorphisms SSet.{u}).rlp t)
    {j : U ⟶ P} {r : P ⟶ U} (hr : j ≫ r = 𝟙 U) (hrt : r ≫ j ≫ t = t) {p : P ⟶ C} {q : U ⟶ C}
    (h : j ≫ p ≫ 𝟙 C = q) : (monomorphisms SSet.{u}).rlp (map j (𝟙 C) h) :=
  (map_mem_iff _ _ h).2
    (rlp_map_of_leftAnodyneExtensions p (leftAnodyneExtensions_of_retraction_over ht hr hrt))

omit [Quasicategory C] in
/-- If the restrictions of cones along `j` and then along `i` are trivial fibrations, so is the
restriction of cones along `i ≫ j`. -/
lemma rlp_map_comp {K L M : SSet.{u}} {i : M ⟶ L} {j : L ⟶ K} {p : K ⟶ C} {q : L ⟶ C} {r : M ⟶ C}
    (hj : j ≫ p ≫ 𝟙 C = q) (hi : i ≫ q ≫ 𝟙 C = r)
    (h₁ : (monomorphisms SSet.{u}).rlp (map j (𝟙 C) hj))
    (h₂ : (monomorphisms SSet.{u}).rlp (map i (𝟙 C) hi)) :
    (monomorphisms SSet.{u}).rlp (map (i ≫ j) (𝟙 C)
      (by rw [Category.assoc, hj, ← hi, Category.comp_id]) : slice p ⟶ slice r) := by
  have := (monomorphisms SSet.{u}).rlp.comp_mem _ _ h₁ h₂
  simpa only [map_comp, Category.comp_id] using this

omit [Quasicategory C] in
/-- If the restrictions of cones along `j` and along `i ≫ j` are trivial fibrations, so is the
restriction of cones along `i`. -/
lemma rlp_map_of_comp_left {K L M : SSet.{u}} {i : M ⟶ L} {j : L ⟶ K} {p : K ⟶ C} {q : L ⟶ C}
    {r : M ⟶ C}
    (hj : j ≫ p ≫ 𝟙 C = q) (hi : i ≫ q ≫ 𝟙 C = r)
    (h₁ : (monomorphisms SSet.{u}).rlp (map j (𝟙 C) hj))
    (h₂ : (monomorphisms SSet.{u}).rlp (map (i ≫ j) (𝟙 C)
      (by rw [Category.assoc, hj, ← hi, Category.comp_id]) : slice p ⟶ slice r)) :
    (monomorphisms SSet.{u}).rlp (map i (𝟙 C) hi) := by
  have := isSplitEpi_of_rlp_monomorphisms h₁
  refine (monomorphisms SSet.{u}).rlp_of_precomp_of_isSplitEpi (p := map j (𝟙 C) hj) ?_
  simpa only [map_comp, Category.comp_id] using h₂

/-- For a quasicategory `C` and a monomorphism `j`, if the restrictions of cones along `i` and along
`i ≫ j` are trivial fibrations, so is the restriction of cones along `j`. -/
lemma rlp_map_of_comp_right {K L M : SSet.{u}} {i : M ⟶ L} {j : L ⟶ K} [Mono j] {p : K ⟶ C}
    {q : L ⟶ C} {r : M ⟶ C}
    (hj : j ≫ p ≫ 𝟙 C = q) (hi : i ≫ q ≫ 𝟙 C = r)
    (h₁ : (monomorphisms SSet.{u}).rlp (map i (𝟙 C) hi))
    (h₂ : (monomorphisms SSet.{u}).rlp (map (i ≫ j) (𝟙 C)
      (by rw [Category.assoc, hj, ← hi, Category.comp_id]) : slice p ⟶ slice r)) :
    (monomorphisms SSet.{u}).rlp (map j (𝟙 C) hj) := by
  obtain rfl : j ≫ p = q := by simpa using hj
  refine RightFibration.rlp_monomorphisms_of_comp (map j (𝟙 C) hj) (map i (𝟙 C) hi) ?_ h₁
  simpa only [map_comp, Category.comp_id] using h₂

/-- If the restrictions of cones to the subcomplexes `V`, `W` and `V ⊓ W` are trivial fibrations,
then so is the restriction of cones to `V ⊔ W`. -/
lemma rlp_map_ι_sup {q : P ⟶ C} {V W : P.Subcomplex}
    (hV : (monomorphisms SSet.{u}).rlp (map V.ι (𝟙 C) (by simp) : slice q ⟶ slice (V.ι ≫ q)))
    (hW : (monomorphisms SSet.{u}).rlp (map W.ι (𝟙 C) (by simp) : slice q ⟶ slice (W.ι ≫ q)))
    (hVW : (monomorphisms SSet.{u}).rlp
      (map (V ⊓ W).ι (𝟙 C) (by simp) : slice q ⟶ slice ((V ⊓ W).ι ≫ q))) :
    (monomorphisms SSet.{u}).rlp
      (map (V ⊔ W).ι (𝟙 C) (by simp) : slice q ⟶ slice ((V ⊔ W).ι ≫ q)) := by
  have sq : Subcomplex.BicartSq (V ⊓ W) V W (V ⊔ W) := ⟨rfl, rfl⟩
  -- The restriction from `W` to `V ⊓ W` is a trivial fibration, hence so is its base change.
  have h₁ : (monomorphisms SSet.{u}).rlp (map (Subcomplex.homOfLE inf_le_right) (𝟙 C) (by simp) :
      slice (W.ι ≫ q) ⟶ slice ((V ⊓ W).ι ≫ q)) :=
    by
      let p : slice q ⟶ slice (W.ι ≫ q) := map W.ι (𝟙 C) (by simp)
      have hp : (monomorphisms SSet.{u}).rlp p := hW
      have := isSplitEpi_of_rlp_monomorphisms hp
      exact (monomorphisms SSet.{u}).rlp_of_precomp_of_isSplitEpi (p := p)
        (by simpa [p] using hVW)
  have h₂ : (monomorphisms SSet.{u}).rlp (map (Subcomplex.homOfLE le_sup_left) (𝟙 C) (by simp) :
      slice ((V ⊔ W).ι ≫ q) ⟶ slice (V.ι ≫ q)) :=
    (monomorphisms SSet.{u}).rlp.of_isPullback
      (isPullback_map_of_isPushout sq.isPushout (p := (V ⊔ W).ι ≫ q) (by simp) (by simp) (by simp)
        (by simp)).flip h₁
  have := rightFibration_map q (V ⊔ W).ι
  -- On the fibres over the slice of `V`, this is a map of contractible Kan complexes.
  have hf {Z : SSet.{u}} {g : Z ⟶ slice (V.ι ≫ q)} (hg : (monomorphisms SSet.{u}).rlp g) (s) :=
    (monomorphisms SSet.{u}).rlp.of_isPullback (fiber.isPullback g s) hg
  have hfac : (map (V ⊔ W).ι (𝟙 C) (by simp) : slice q ⟶ slice ((V ⊔ W).ι ≫ q)) ≫
      (map (Subcomplex.homOfLE le_sup_left) (𝟙 C) (by simp) : _ ⟶ slice (V.ι ≫ q)) =
        map V.ι (𝟙 C) (by simp) := by simp
  refine (RightFibration.rlp_monomorphisms_iff_forall_isWeakHomotopyEquivalence_fiber_map _ _ hfac
    fun s ↦ ((rlp_monomorphisms_iff_kanComplex_and_isWeaklyContractible_of_isTerminal
      stdSimplex.isTerminalObj₀ _).1 (hf h₂ s)).1).2 fun s ↦ ?_
  have := isWeakHomotopyEquivalence_of_rlp_monomorphisms (hf h₂ s)
  have : IsWeakHomotopyEquivalence (fiber.map _ hfac s ≫ stdSimplex.isTerminalObj₀.from _) := by
    rw [stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (stdSimplex.isTerminalObj₀.from _)]
    exact isWeakHomotopyEquivalence_of_rlp_monomorphisms (hf hV s)
  exact .of_postcomp _ (stdSimplex.isTerminalObj₀.from _)

omit [Quasicategory C] in
/-- If the restriction of cones along the inclusion of `D` is a trivial fibration, then maps
out of `K' ⋆ P` and `K ⋆ D` agreeing on `K' ⋆ D` extend to `K ⋆ P`. -/
lemma exists_map_comp_eq_of_rlp {D : P.Subcomplex} {K' K : SSet.{u}} (j : K' ⟶ K) [Mono j]
    (g₁ : join K' P ⟶ C) (g₂ : join K D ⟶ C)
    (h : join.map (𝟙 _) D.ι ≫ g₁ = join.map j (𝟙 _) ≫ g₂)
    (hD : (monomorphisms SSet.{u}).rlp (map D.ι (𝟙 C) (by simp) :
      slice (join.inr _ _ ≫ g₁) ⟶ slice (D.ι ≫ join.inr _ _ ≫ g₁))) :
    ∃ ψ : join K P ⟶ C, join.map j (𝟙 _) ≫ ψ = g₁ ∧ join.map (𝟙 _) D.ι ≫ ψ = g₂ := by
  have h' : join.inr _ _ ≫ g₂ = D.ι ≫ join.inr _ _ ≫ g₁ := by
    simpa using congr(join.inr _ _ ≫ $h).symm
  have sq : CommSq (homEquiv.symm ⟨g₁, rfl⟩) j (map D.ι (𝟙 C) (by simp) :
      slice (join.inr _ _ ≫ g₁) ⟶ slice (D.ι ≫ join.inr _ _ ≫ g₁))
      (homEquiv.symm ⟨g₂, h'⟩) := ⟨hom_ext (by simp [h])⟩
  have := hD j (monomorphisms.infer_property j)
  refine ⟨(homEquiv sq.lift).val, ?_, ?_⟩
  · have := congr((homEquiv $sq.fac_left).val)
    rwa [homEquiv_comp_coe, Equiv.apply_symm_apply] at this
  · have := congr((homEquiv $sq.fac_right).val)
    rwa [homEquiv_comp_map_coe, Equiv.apply_symm_apply, Category.comp_id] at this

/-- Let `t : P ⟶ Q` be a trivial fibration. A map out of `∂Δ[n + 1] ⋆ P` whose restriction to the
last vertex is a limit cone over `Q`, pulled back along `t`, extends to `Δ[n + 1] ⋆ P`. -/
lemma IsLimit.exists_map_boundary_ι_comp_eq {t : P ⟶ Q} (ht : (monomorphisms SSet.{u}).rlp t)
    {q : Q ⟶ C} {c : (slice q) _⦋0⦌} (hc : IsLimit q c) {n : ℕ}
    (g : join ∂Δ[n + 1] P ⟶ C) (ℓ : Δ[0] ⟶ (∂Δ[n + 1] : SSet.{u}))
    (hℓ : ℓ ≫ ∂Δ[n + 1].ι = stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last _)))
    (hg : join.map ℓ (𝟙 _) ≫ g = join.map (𝟙 _) t ≫ (objEquiv c).val) :
    ∃ ψ : join Δ[n + 1] P ⟶ C, join.map ∂Δ[n + 1].ι (𝟙 _) ≫ ψ = g := by
  have hinr : join.inr _ _ ≫ g = t ≫ q := by
    simpa [(objEquiv c).property] using congr(join.inr _ _ ≫ $hg)
  -- The pullback of `c` along `t` is a limit cone: restrict along a section of `t`.
  have hc' : IsLimit (t ≫ q) ((map t (𝟙 C) (by simp)).app _ c) := by
    have := isSplitEpi_of_rlp_monomorphisms ht
    have hs := rlp_map_of_retraction_over ht (IsSplitEpi.id t) (by simp) (p := t ≫ q)
      (q := q) (by simp)
    rw [isLimit_iff, ← isTerminalVertex_iff_of_rlp_monomorphisms hs, ← NatTrans.comp_app_apply,
      map_comp, ← isLimit_iff]
    simpa using hc
  have hℓ' : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)) ≫ boundary.ι 0 = ℓ := by
    rw [← cancel_mono ∂Δ[n + 1].ι]
    exact (boundary.lastVertex_ι n).trans hℓ.symm
  obtain ⟨τ, hτ⟩ := (isTerminalVertex_iff _).1 ((isLimit_iff _).1 hc')
    (homEquiv.symm ⟨g, hinr⟩) (by
    rw [yonedaEquiv_naturality, reassoc_of% hℓ']
    refine objEquiv.injective (Subtype.ext ?_)
    rw [stdSimplex.yonedaEquiv_eq_app_id, objEquiv_app_coe, objEquiv_map_app_coe, homEquiv_comp_coe]
    simpa using hg)
  refine ⟨(homEquiv τ).val, ?_⟩
  have := congr((homEquiv $hτ).val)
  rwa [homEquiv_comp_coe, Equiv.apply_symm_apply, eq_comm] at this

end slice

namespace coslice

omit [Quasicategory C] in
/-- If the restrictions of cocones along `j` and then along `i` are trivial fibrations, so is the
restriction of cocones along `i ≫ j`. -/
lemma rlp_map_comp {K L M : SSet.{u}} {i : M ⟶ L} {j : L ⟶ K} {p : K ⟶ C} {q : L ⟶ C} {r : M ⟶ C}
    (hj : j ≫ p ≫ 𝟙 C = q) (hi : i ≫ q ≫ 𝟙 C = r)
    (h₁ : (monomorphisms SSet.{u}).rlp (map j (𝟙 C) hj))
    (h₂ : (monomorphisms SSet.{u}).rlp (map i (𝟙 C) hi)) :
    (monomorphisms SSet.{u}).rlp (map (i ≫ j) (𝟙 C)
      (by rw [Category.assoc, hj, ← hi, Category.comp_id]) : coslice p ⟶ coslice r) := by
  have := (monomorphisms SSet.{u}).rlp.comp_mem _ _ h₁ h₂
  simpa only [map_comp, Category.comp_id] using this

omit [Quasicategory C] in
/-- If the restrictions of cocones along `j` and along `i ≫ j` are trivial fibrations, so is the
restriction of cocones along `i`. -/
lemma rlp_map_of_comp_left {K L M : SSet.{u}} {i : M ⟶ L} {j : L ⟶ K} {p : K ⟶ C} {q : L ⟶ C}
    {r : M ⟶ C}
    (hj : j ≫ p ≫ 𝟙 C = q) (hi : i ≫ q ≫ 𝟙 C = r)
    (h₁ : (monomorphisms SSet.{u}).rlp (map j (𝟙 C) hj))
    (h₂ : (monomorphisms SSet.{u}).rlp (map (i ≫ j) (𝟙 C)
      (by rw [Category.assoc, hj, ← hi, Category.comp_id]) : coslice p ⟶ coslice r)) :
    (monomorphisms SSet.{u}).rlp (map i (𝟙 C) hi) := by
  have := isSplitEpi_of_rlp_monomorphisms h₁
  refine (monomorphisms SSet.{u}).rlp_of_precomp_of_isSplitEpi (p := map j (𝟙 C) hj) ?_
  simpa only [map_comp, Category.comp_id] using h₂

/-- For a quasicategory `C` and a monomorphism `j`, if the restrictions of cocones along `i` and
along `i ≫ j` are trivial fibrations, so is the restriction of cocones along `j`. -/
lemma rlp_map_of_comp_right {K L M : SSet.{u}} {i : M ⟶ L} {j : L ⟶ K} [Mono j] {p : K ⟶ C}
    {q : L ⟶ C} {r : M ⟶ C}
    (hj : j ≫ p ≫ 𝟙 C = q) (hi : i ≫ q ≫ 𝟙 C = r)
    (h₁ : (monomorphisms SSet.{u}).rlp (map i (𝟙 C) hi))
    (h₂ : (monomorphisms SSet.{u}).rlp (map (i ≫ j) (𝟙 C)
      (by rw [Category.assoc, hj, ← hi, Category.comp_id]) : coslice p ⟶ coslice r)) :
    (monomorphisms SSet.{u}).rlp (map j (𝟙 C) hj) := by
  obtain rfl : j ≫ p = q := by simpa using hj
  refine LeftFibration.rlp_monomorphisms_of_comp (map j (𝟙 C) hj) (map i (𝟙 C) hi) ?_ h₁
  simpa only [map_comp, Category.comp_id] using h₂

end coslice

section retractions

variable {ι : Type*} [LinearOrder ι] {t : P ⟶ Q} {r : ι → (P ⟶ P)}

/-- Let `t : P ⟶ Q` be a trivial fibration, and let `r j` be a finite nonempty family of idempotents
of `P` over `Q` with `r l ≫ r j ≫ r l = r l ≫ r j` for `j < l`. For a diagram `q : P ⟶ C` in a
quasicategory, restricting cones over `q` to the union of the images of the `r j` is a trivial
fibration. -/
theorem slice.rlp_map_ι_iSup_range [Finite ι] [Nonempty ι] (ht : (monomorphisms SSet.{u}).rlp t)
    (hr : ∀ j, r j ≫ r j = r j)
    (hcomm : ∀ j l, j < l → r l ≫ r j ≫ r l = r l ≫ r j) (hrt : ∀ j, r j ≫ t = t) (q : P ⟶ C) :
    (monomorphisms SSet.{u}).rlp (slice.map (⨆ j, Subcomplex.range (r j)).ι (𝟙 C) (by simp) :
      slice q ⟶ slice ((⨆ j, Subcomplex.range (r j)).ι ≫ q)) := by
  classical
  have := Fintype.ofFinite ι
  let 𝓡 : Set P.Subcomplex := {V | (monomorphisms SSet.{u}).rlp
    (slice.map V.ι (𝟙 C) (by simp) : slice q ⟶ slice (V.ι ≫ q))}
  let 𝓥 : Set P.Subcomplex :=
    {V | ∃ S : Finset ι, V = S.inf fun j ↦ Subcomplex.range (r j)}
  have h : Finset.univ.sup (fun j ↦ Subcomplex.range (r j)) ∈ 𝓡 := by
    refine TauCeti.finset_sup_mem_of_inf_closed (𝓥 := 𝓥)
      (fun V hV W hW hVW ↦ slice.rlp_map_ι_sup hV hW hVW) ?_ ?_
      Finset.univ_nonempty _ fun j _ ↦ ⟨{j}, by simp⟩
    · rintro _ ⟨S, rfl⟩
      obtain ⟨ρ, hρt, hρ, hρ'⟩ := TauCeti.exists_common_retraction_of_idempotents hr hcomm hrt S
      have hle : Subcomplex.range ρ ≤ S.inf fun j ↦ Subcomplex.range (r j) :=
        Finset.le_inf fun j hj ↦ (Subfunctor.range_le_range_iff_of_idempotent (hr j) ρ).2 (hρ j hj)
      have hι : (S.inf fun j ↦ Subcomplex.range (r j)).ι ≫ ρ =
          (S.inf fun j ↦ Subcomplex.range (r j)).ι := hρ' _ _ fun j hj ↦
        (Subfunctor.range_le_range_iff_of_idempotent (hr j) _).1 (by
          simpa using Finset.inf_le hj)
      refine slice.rlp_map_of_retraction_over ht (r := Subcomplex.lift ρ hle) ?_ ?_ _
      · rw [← cancel_mono (Subcomplex.ι _), Category.assoc, Subcomplex.lift_ι, hι, Category.id_comp]
      · rw [Subcomplex.lift_ι_assoc, hρt]
    · rintro _ ⟨S, rfl⟩ _ ⟨S', rfl⟩
      exact ⟨S ∪ S', Finset.inf_union.symm⟩
  rw [Finset.sup_eq_iSup] at h
  simp only [Finset.mem_univ, iSup_pos] at h
  exact h

end retractions

section Prism

open MonoidalCategory CartesianMonoidalCategory Subcomplex join join.prism

variable {K : SSet.{u}}

/-- For `i < m`, every map from stage `i` of the prism filtration of `(X ⋆ K) × Δ[m]` to a
quasicategory extends to stage `i + 1`: the piece between them is attached along an inner anodyne
map. -/
lemma join.prism.exists_extension_stage_succ {X : SSet.{u}} (A : X.Subcomplex) {m i : ℕ}
    (hi : i < m) (g : (stage A K m i : SSet) ⟶ C) :
    ∃ g' : (stage A K m (i + 1) : SSet) ⟶ C,
      Subfunctor.homOfLe (stage_mono A K m i.le_succ) ≫ g' = g := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi.le
  have hj : 0 < j := by omega
  have hpre := preimage_stage_piece A K i j hj
  set A' := unionProd A ∂Δ[i]
  set B' := (⊤ : K.Subcomplex).prod Λ[j, 0]
  have hB' : leftAnodyneExtensions B'.ι := by
    rw [show B' = _ from (unionProd_bot_left _).symm]
    exact leftAnodyneExtensions_unionProd_ι _ _
      (leftAnodyneExtensions.horn_ι (Fin.lt_def.2 (by simpa using hj)))
  have hle : range ((unionJoin A' B').ι ≫ piece X K i j) ≤ stage A K (i + j) i := by
    rw [range_comp, image_le_iff, hpre]
    exact (Subfunctor.range_ι _).le
  have hlift : HasLiftingProperty (unionJoin A' B').ι (terminal.from C) :=
    (slice.forall_hasLiftingProperty_restrictionMap_iff_of_isPushout A'.ι B'.ι _
      (unionJoin.isPushout A' B') (unionJoin.ι₁_ι A' B') (unionJoin.ι₂_ι A' B')).1 fun σ ↦
        slice.rlp_restrictionMap B'.ι hB' _ σ A'.ι
          (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq (Subcomplex.lift _ hle ≫ g) (unionJoin A' B').ι (terminal.from C)
      (terminal.from _) := ⟨terminal.hom_ext _ _⟩
  refine Subfunctor.exists_extension_of_le_sup_range _ (piece X K i j)
    (fun d ↦ ((mono_iff_injective ((piece X K i j).app d)).1 inferInstance).injOn)
    (stage_mono A K _ i.le_succ)
    (stage_succ A K i j).le g sq.lift fun d x hx ↦ ?_
  have hx' : x ∈ (unionJoin A' B').obj d := by rw [← hpre]; exact hx
  have hfac := ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left d) ⟨x, hx'⟩
  have hlift' : (Subcomplex.lift _ hle).app d ⟨x, hx'⟩ = ⟨(piece X K i j).app d x, hx⟩ :=
    Subtype.ext ((Subcomplex.lift_app_coe _ hle _).trans (by simp))
  rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply, hlift'] at hfac
  rw [← hfac]
  simp

omit [Quasicategory C] in
/-- The last piece of the prism filtration is attached along the join of the boundary of
`Δ[n] × Δ[m]` with `K × Δ[0]`. A map on the preceding stage extends across it when the
restriction to the corner `({n} ⋆ K) × {m}` is a limit cone. -/
private lemma exists_extension_stage_last {n m : ℕ} (hnm : n ≠ 0 ∨ m ≠ 0)
    {p : K ⟶ C} {c : (slice p) _⦋0⦌} (hc : slice.IsLimit p c) (g : (stage ∂Δ[n] K m m : SSet) ⟶ C)
    (hcg : (slice.objEquiv c).val =
      corner hnm (Fin.last n) (Fin.last m) K ≫ Subfunctor.homOfLe (le_stage ∂Δ[n] K m m) ≫ g) :
    ∃ g' : (stage ∂Δ[n] K m (m + 1) : SSet) ⟶ C,
      Subfunctor.homOfLe (stage_mono ∂Δ[n] K m m.le_succ) ≫ g' = g := by
  have hpre := preimage_stage_piece_last ∂Δ[n] K m
  set A' := unionProd ∂Δ[n] ∂Δ[m]
  have hle : range (map A'.ι (𝟙 (K ⊗ Δ[0])) ≫ piece Δ[n] K m 0) ≤ stage ∂Δ[n] K m m := by
    rw [range_comp, image_le_iff, hpre]
  -- The restriction of `g` to the attaching locus, as a family of cones over `K × Δ[0]`.
  let τ : join (A' : SSet) (K ⊗ Δ[0]) ⟶ C := Subcomplex.lift _ hle ≫ g
  let F : (A' : SSet) ⟶ slice (join.inr _ _ ≫ τ) := slice.homEquiv.symm ⟨τ, rfl⟩
  let x := boundary.cornerVertex hnm (Fin.last n) (Fin.last m)
  -- The cone of `F` at the corner is `c`, up to the isomorphism `K ≅ K × Δ[0]`.
  let iK : K ⟶ K ⊗ Δ[0] := (fstStdSimplexZeroIso K).inv
  have hval : map (𝟙 Δ[0]) iK ≫ (slice.objEquiv (F.app _ x)).val = (slice.objEquiv c).val := by
    rw [slice.homEquiv_symm_app_coe, hcg, ← Category.assoc, ← map_comp]
    simp only [Category.id_comp, Category.comp_id, τ, ← Category.assoc]
    congr 1
    rw [← cancel_mono (stage ∂Δ[n] K m m).ι]
    simp only [Category.assoc, Subcomplex.lift_ι, Subfunctor.homOfLe_ι]
    rw [← map_comp_assoc, Category.comp_id, show iK = _ from fstStdSimplexZeroIso_inv K]
    exact map_cornerVertex_piece hnm (Fin.last n) K
  have hp : iK ≫ (join.inr _ _ ≫ τ) ≫ 𝟙 C = p := by
    rw [Category.comp_id, ← (slice.objEquiv c).property, ← hval, join.inr_map_assoc,
      (slice.objEquiv (F.app _ x)).property]
  have hFx : (slice.map iK (𝟙 C) hp).app _ (F.app _ x) = c :=
    slice.objEquiv.injective (Subtype.ext (by rw [slice.objEquiv_map_app_coe,
      Category.comp_id, hval]))
  -- Extend the family of cones over `Δ[n] × Δ[m]`, and glue the extension to `g`.
  obtain ⟨G, hG⟩ := exists_extension_unionProd_of_isTerminalVertex F
    (boundary.cornerVertex_val hnm _ _)
    ((slice.isLimit_iff _).1 ((slice.isLimit_map_iff_of_isIso iK (𝟙 C) hp _).1 (hFx ▸ hc)))
  refine Subfunctor.exists_extension_of_le_sup_range _ (piece Δ[n] K m 0)
    (fun d ↦ ((mono_iff_injective ((piece Δ[n] K m 0).app d)).1 inferInstance).injOn)
    (stage_mono _ K _ m.le_succ)
    (stage_succ ∂Δ[n] K m 0).le g (slice.homEquiv G).val fun d y hy ↦ ?_
  have hy' : y ∈ (range (map A'.ι (𝟙 (K ⊗ Δ[0])))).obj d := by rw [← hpre]; exact hy
  obtain ⟨z, rfl⟩ := hy'
  have h := congrArg (fun F ↦ (slice.homEquiv F).val) hG
  simp only [slice.homEquiv_comp_coe] at h
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, h, Equiv.apply_symm_apply]
  -- Unfolding τ, Subcomplex.lift sends the simplex to the value of the piece map
  -- equipped with the proof of membership in the preceding stage.
  rfl

/-- **Extension of prisms over a limit cone.** Let `C` be a quasicategory, and let `n` and `m`
be natural numbers that are not both zero. A map to `C` from the union of `(∂Δ[n] ⋆ K) × Δ[m]`
and `(Δ[n] ⋆ K) × ∂Δ[m]` extends to `(Δ[n] ⋆ K) × Δ[m]` when its restriction to the corner
`({n} ⋆ K) × {m}` is a limit cone. -/
theorem slice.IsLimit.exists_extension_unionProd {n m : ℕ}
    (hnm : n ≠ 0 ∨ m ≠ 0) (f : (unionProd (range (join.map ∂Δ[n].ι (𝟙 K))) ∂Δ[m] : SSet) ⟶ C)
    {p : K ⟶ C} {c : (slice p) _⦋0⦌} (hc : slice.IsLimit p c)
    (hcf : (slice.objEquiv c).val = corner hnm (Fin.last n) (Fin.last m) K ≫ f) :
    ∃ g : join Δ[n] K ⊗ Δ[m] ⟶ C, (unionProd _ _).ι ≫ g = f := by
  have key : ∀ i ≤ m + 1, ∃ g : (stage ∂Δ[n] K m i : SSet) ⟶ C,
      Subfunctor.homOfLe (le_stage ∂Δ[n] K m i) ≫ g = f := by
    intro i hi
    induction i with
    | zero =>
      refine ⟨Subfunctor.homOfLe (stage_zero ∂Δ[n] K m).le ≫ f, ?_⟩
      have hid : Subfunctor.homOfLe (le_refl (unionProd (range (join.map ∂Δ[n].ι (𝟙 K))) ∂Δ[m])) =
          𝟙 _ := by
        rw [← cancel_mono (Subfunctor.ι _), Subfunctor.homOfLe_ι, Category.id_comp]
      rw [← Category.assoc, Subfunctor.homOfLe_comp_homOfLe, hid, Category.id_comp]
    | succ i ih =>
      obtain ⟨g, hg⟩ := ih (by omega)
      obtain hi | rfl := Nat.lt_or_eq_of_le (Nat.le_of_succ_le_succ hi)
      · obtain ⟨g', hg'⟩ := exists_extension_stage_succ ∂Δ[n] hi g
        exact ⟨g', by rw [← hg, ← hg', ← Category.assoc, Subfunctor.homOfLe_comp_homOfLe]⟩
      · obtain ⟨g', hg'⟩ := exists_extension_stage_last hnm hc g (by rw [hcf, hg])
        exact ⟨g', by rw [← hg, ← hg', ← Category.assoc, Subfunctor.homOfLe_comp_homOfLe]⟩
  obtain ⟨g, hg⟩ := key (m + 1) le_rfl
  refine ⟨(topIso _).inv ≫ Subfunctor.homOfLe (stage_last ∂Δ[n] K m).ge ≫ g, ?_⟩
  have h : (unionProd _ _).ι ≫ (topIso _).inv ≫ Subfunctor.homOfLe (stage_last ∂Δ[n] K m).ge =
      Subfunctor.homOfLe (le_stage ∂Δ[n] K m (m + 1)) := by
    rw [← cancel_mono (Subfunctor.ι _)]
    simp
  rw [reassoc_of% h, hg]

end Prism

end SSet
