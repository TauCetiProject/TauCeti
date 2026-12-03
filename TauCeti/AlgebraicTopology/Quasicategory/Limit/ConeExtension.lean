/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.Slice
public import TauCeti.AlgebraicTopology.SimplicialSet.Join.Pushout
import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.Fiberwise
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.DeformationRetract
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.TrivialFibration
import TauCeti.CategoryTheory.Subfunctor.Basic

/-!
# Extending families of cones

Let `C` be a quasicategory. This file gives two criteria for extending a map `K' ⋆ P ⟶ C` along a
monomorphism `K' ⟶ K`.

For the first one, the extension is prescribed on `K ⋆ D`, where `D` is a subcomplex of `P` such
that the restriction `C_{/q} ⟶ C_{/q|D}` is a trivial fibration. We show that this holds for the
following subcomplexes. Let `t : P ⟶ Q` be a trivial fibration, and `r j` a finite nonempty family
of idempotents of `P` over `Q`, indexed by a linear order, with `r l ≫ r j ≫ r l = r l ≫ r j` for
`j < l`. Then `D` may be the union of the images of the `r j`. Indeed, every intersection of such
images is a retract of `P` over `Q`, so that its inclusion is left anodyne, and the union is treated
by descent.

For the second one, the restriction of `∂Δ[n + 1] ⋆ P ⟶ C` to the last vertex is the pullback of a
limit cone over `Q` along a trivial fibration `P ⟶ Q`.

## Main results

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
    (h : j ≫ p ≫ 𝟙 C = q) : (monomorphisms SSet.{u}).rlp (map j (𝟙 C) h) := by
  obtain rfl : j ≫ p = q := by simpa using h
  -- The restriction of cones is the relative slice map of `C ⟶ ⊤_`, followed by an isomorphism.
  have : IsIso (map j (𝟙 _) (by simp) :
      slice (p ≫ terminal.from C) ⟶ slice (j ≫ p ≫ terminal.from C)) :=
    isIso_of_isTerminal (isTerminal _ terminalIsTerminal) (isTerminal _ terminalIsTerminal) _
  rw [← restrictionMap_fst j (terminal.from C) p]
  exact (cancel_right_of_respectsIso _ _ _).2
    (rlp_restrictionMap j (leftAnodyneExtensions_of_retraction_over ht hr hrt) _ p)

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
    rlp_monomorphisms_of_precomp hW (by simpa using hVW)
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
    rw [← cancel_mono ∂Δ[n + 1].ι, hℓ, Category.assoc, boundary.ι_ι]
    exact (stdSimplex.map_comp _ _).symm.trans (congrArg stdSimplex.map (by ext; rfl))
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

/-- If `𝓡` is closed under the joins `V ⊔ W` for which `V ⊓ W` is in `𝓡`, and contains a set `𝓥`
closed under meets, then it contains the finite nonempty joins of elements of `𝓥`. -/
private lemma finsetSup_mem {α : Type*} [DistribLattice α] [OrderBot α] {𝓡 𝓥 : Set α}
    (h𝓡 : ∀ V ∈ 𝓡, ∀ W ∈ 𝓡, V ⊓ W ∈ 𝓡 → V ⊔ W ∈ 𝓡) (h𝓥 : 𝓥 ⊆ 𝓡)
    (hinf : ∀ V ∈ 𝓥, ∀ W ∈ 𝓥, V ⊓ W ∈ 𝓥) {ι : Type*} {S : Finset ι} (hS : S.Nonempty) :
    ∀ V : ι → α, (∀ j ∈ S, V j ∈ 𝓥) → S.sup V ∈ 𝓡 := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a =>
    intro V hV
    simpa using h𝓥 (hV a (by simp))
  | cons a S ha _ ih =>
    intro V hV
    rw [Finset.sup_cons]
    refine h𝓡 _ (h𝓥 (hV a (by simp))) _ (ih V fun j hj ↦ hV j (by simp [hj])) ?_
    rw [Finset.sup_inf_distrib_left]
    exact ih _ fun j hj ↦ hinf _ (hV a (by simp)) _ (hV j (by simp [hj]))

section retractions

variable {ι : Type*} [LinearOrder ι] {t : P ⟶ Q} {r : ι → (P ⟶ P)}

/-- The composite of the idempotents `r j` for `j ∈ S`, in decreasing order, retracts `P` onto the
intersection of their images. -/
private lemma exists_retraction (hr : ∀ j, r j ≫ r j = r j)
    (hcomm : ∀ j l, j < l → r l ≫ r j ≫ r l = r l ≫ r j) (hrt : ∀ j, r j ≫ t = t) (S : Finset ι) :
    ∃ ρ : P ⟶ P, ρ ≫ t = t ∧ (∀ j ∈ S, ρ ≫ r j = ρ) ∧
      ∀ (Z : SSet.{u}) (z : Z ⟶ P), (∀ j ∈ S, z ≫ r j = z) → z ≫ ρ = z := by
  induction S using Finset.induction_on_min with
  | empty => exact ⟨𝟙 P, by simp⟩
  | insert a S ha ih =>
    obtain ⟨ρ, hρt, hρ, hρ'⟩ := ih
    refine ⟨ρ ≫ r a, by rw [Category.assoc, hrt, hρt], fun j hj ↦ ?_, fun Z z hz ↦ ?_⟩
    · obtain rfl | hj := Finset.mem_insert.1 hj
      · rw [Category.assoc, hr]
      · rw [← hρ j hj]
        simp only [Category.assoc, hcomm a j (ha j hj)]
    · rw [← Category.assoc, hρ' Z z fun j hj ↦ hz j (by simp [hj]), hz a (by simp)]

/-- A map lands in the image of an idempotent iff it is fixed by it. -/
private lemma range_le_range_iff {Z : SSet.{u}} {s : P ⟶ P} (hs : s ≫ s = s) (z : Z ⟶ P) :
    Subcomplex.range z ≤ Subcomplex.range s ↔ z ≫ s = z := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hι : (Subcomplex.range s).ι ≫ s = (Subcomplex.range s).ι := by
      rw [← cancel_epi (Subcomplex.toRange s), Subcomplex.toRange_ι_assoc, hs,
        Subcomplex.toRange_ι]
    rw [← Subcomplex.lift_ι z h, Category.assoc, hι]
  · rw [← h]
    exact Subfunctor.range_comp_le _ _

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
    refine finsetSup_mem (𝓥 := 𝓥) (fun V hV W hW hVW ↦ slice.rlp_map_ι_sup hV hW hVW) ?_ ?_
      Finset.univ_nonempty _ fun j _ ↦ ⟨{j}, by simp⟩
    · rintro _ ⟨S, rfl⟩
      obtain ⟨ρ, hρt, hρ, hρ'⟩ := exists_retraction hr hcomm hrt S
      have hle : Subcomplex.range ρ ≤ S.inf fun j ↦ Subcomplex.range (r j) :=
        Finset.le_inf fun j hj ↦ (range_le_range_iff (hr j) ρ).2 (hρ j hj)
      have hι : (S.inf fun j ↦ Subcomplex.range (r j)).ι ≫ ρ =
          (S.inf fun j ↦ Subcomplex.range (r j)).ι := hρ' _ _ fun j hj ↦
        (range_le_range_iff (hr j) _).1 (by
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

end SSet
