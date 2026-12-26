/-
Copyright (c) 2026 Richard Eager. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Eager, The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Schubert.FlagRefinement.GlobalProduct
public import TauCeti.Data.Finset.GapIndex

/-!
# Independence of gaps in a partial flag

Let a strictly increasing map `e : Fin m → Fin n` pick positions to retain in a flag of
quotient ranks `q`. For each of the `m + 1` gaps, the intermediate flag keeps the retained
positions and adds all other positions in that gap. The original flag space is the product
of these intermediate spaces over the retained one. Quotient ranks may repeat. The two
outside gaps are included, and with no retained positions the unique gap is the entire list.

* `GrassmannianFlag.existsUnique_restrict_gapSteps` glues the kernel flags in a module.
  Kernels in distinct gaps are nested by transitivity through a retained kernel.
* `flagSchemeRefinementFanIsLimit` proves the product property for flag schemes over an
  affine base by testing points over all algebras, including nonreduced ones.
* `AlgebraicGeometry.Scheme.Modules.flagBundleRefinementFanIsLimit` gives the product
  for a quasi-coherent sheaf on any scheme. Apply `isLimitOfPreserves` to pull it back
  along an arbitrary family of retained flags.

For the complete flag over a partial flag, compare M. Brion, *Lectures on the geometry
of flag varieties*, §1.2, p. 7. Here we establish the independence of the choices, leaving
the identification of each factor with flags in a successive quotient separate.

Adapted from Richard Eager's unpublished Lean formalization of Grassmannians,
`Grassmannians.Refinement.StepsProduct` and `Grassmannians.Refinement.ChartProduct`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Module.Grassmannian
open Finset (univ)

noncomputable section

universe u v

variable {m n : ℕ} {e : Fin m → Fin n}

namespace TauCeti.AlgebraicGeometry.GrassmannianFlag

variable {A : Type u} {M : Type v} [CommRing A] [AddCommGroup M] [Module A M]
  {q : Fin n → ℕ} (F : GrassmannianFlag A M (q ∘ e)) (he : StrictMono e)
  (G : ∀ t, GrassmannianFlag A M (q ∘ (he.gapSteps univ t).entries))
  (hG : ∀ t i, ((G t).val ((he.gapSteps univ t).retain i)).toSubmodule = (F.val i).toSubmodule)

include hG in
-- A position in two distinct gaps must be retained. In one gap the enumeration is injective.
private theorem exists_toSubmodule_eq_gapSteps (i : Fin n) :
    ∃ V : G(q i, M; A), ∀ t j, (he.gapSteps univ t).entries j = i →
      V.toSubmodule = ((G t).val j).toSubmodule := by
  obtain ⟨j, hj⟩ := (he.exists_gapSteps_entries_eq_iff univ (he.gapIndex i) (x := i)).mpr
    (.inr ⟨Finset.mem_univ _, rfl⟩)
  -- The rank of the chosen point is indexed by its position, so substitute that position.
  generalize ht : he.gapIndex i = t at j hj
  subst i
  refine ⟨(G t).val j, fun s k hk ↦ ?_⟩
  by_cases h : s = t
  · subst s
    rw [(he.strictMono_gapSteps_entries univ t).injective hk]
  obtain ⟨l, hl⟩ := ((he.exists_gapSteps_entries_eq_iff univ s).mp ⟨k, hk⟩).resolve_right
    fun hs ↦ h (hs.2.symm.trans ht)
  have hj := (he.strictMono_gapSteps_entries univ t).injective
    (((he.gapSteps univ t).entries_retain l).trans hl)
  have hk' := (he.strictMono_gapSteps_entries univ s).injective
    (((he.gapSteps univ s).entries_retain l).trans (hl.trans hk.symm))
  rw [← hj, ← hk', hG, hG]

include hG in
/-- Intermediate flags with prescribed kernels at the retained positions come from a unique
flag. Its restriction to each gap gives the specified intermediate flag. -/
theorem existsUnique_restrict_gapSteps :
    ∃! H : GrassmannianFlag A M q, H.restrict he.monotone = F ∧
      ∀ t, H.restrict (he.gapSteps univ t).entries_mono = G t := by
  choose V hV using exists_toSubmodule_eq_gapSteps F he G hG
  have nested (t : Fin (m + 1)) {i j : Fin n}
      (hi : i ∈ Set.range (he.gapSteps univ t).entries)
      (hj : j ∈ Set.range (he.gapSteps univ t).entries)
      (hij : i ≤ j) : (V i).toSubmodule ≤ (V j).toSubmodule := by
    obtain ⟨a, rfl⟩ := hi
    obtain ⟨b, rfl⟩ := hj
    rw [hV _ t a rfl, hV _ t b rfl]
    exact (G t).mono ((he.strictMono_gapSteps_entries univ t).le_iff_le.mp hij)
  have visible (i : Fin n) : i ∈ Set.range (he.gapSteps univ (he.gapIndex i)).entries :=
    (he.exists_gapSteps_entries_eq_iff univ _).mpr (.inr ⟨Finset.mem_univ _, rfl⟩)
  have increasing (i j : Fin n) (hij : i < j) : (V i).toSubmodule ≤ (V j).toSubmodule := by
    by_cases h : he.gapIndex i = he.gapIndex j
    · exact nested _ (visible i) (h.symm ▸ visible j) hij.le
    obtain ⟨k, hi, hj⟩ := he.exists_le_apply_lt_of_gapIndex_ne hij.le h
    have hk (t) : e k ∈ Set.range (he.gapSteps univ t).entries :=
      ⟨_, (he.gapSteps univ t).entries_retain k⟩
    exact (nested _ (visible i) (hk _) hi).trans (nested _ (hk _) (visible j) hj.le)
  refine ⟨⟨V, fun i j ↦ increasing i j⟩, ⟨ext ?_, fun t ↦ ext ?_⟩, ?_⟩
  · intro i
    rw [restrict_val]
    exact (hV _ 0 _ ((he.gapSteps univ 0).entries_retain i)).trans (hG 0 i)
  · intro i
    rw [restrict_val]
    exact hV _ t i rfl
  rintro H ⟨_, hH⟩
  apply ext
  intro i
  obtain ⟨j, hj⟩ := visible i
  -- Compare kernels to avoid transporting the point across the dependent rank q i.
  have h := hV _ _ _ hj
  rw [← hH, restrict_val] at h
  exact (congrArg (fun k ↦ (H.val k).toSubmodule) hj.symm).trans h.symm

end TauCeti.AlgebraicGeometry.GrassmannianFlag

namespace TauCeti.AlgebraicGeometry.FlagRefinement

variable (R M : Type u) [CommRing R] [AddCommGroup M] [Module R M] (q : Fin n → ℕ)

section Points

variable {R M} {A : Type u} [CommRing A] [Algebra R A]
  (x : Over.mk (Spec.algebraMap R A) ⟶ flagScheme R M (q ∘ e))

private theorem toSubmodule_flagSchemeHomEquiv_retain (d : IntermediateSteps e)
    (y : Over.mk (Spec.algebraMap R A) ⟶ flagScheme R M (q ∘ d.entries))
    (h : y.left ≫ (intermediateFlagScheme R M q d).hom = x.left) (i : Fin m) :
    ((flagSchemeHomEquiv y).val (d.retain i)).toSubmodule =
      ((flagSchemeHomEquiv x).val i).toSubmodule := by
  -- For e = k ∘ r the transport of the intermediate flag scheme is the identity.
  obtain ⟨l, k, r, hk, hr, rfl⟩ := d
  simp only [intermediateFlagScheme, Over.mk_hom, eqToHom_refl, Category.comp_id] at h
  have hy : y ≫ flagSchemeForget R M (q ∘ k) hr = x := Over.OverMorphism.ext h
  -- The rank lists (q ∘ k) ∘ r and q ∘ (k ∘ r) agree by function composition.
  have heq := flagSchemeHomEquiv_comp_flagSchemeForget (q := q ∘ k) hr y
  rw [hy] at heq
  simpa only [GrassmannianFlag.restrict_val] using
    (congrArg (fun N ↦ (N.val i).toSubmodule) heq).symm

private theorem bijective_comp_intermediateFlagSchemeProjection (he : StrictMono e) :
    Function.Bijective (fun a : Over.mk x.left ⟶ Over.mk (flagSchemeForget R M q he.monotone).left ↦
      fun t ↦ a ≫ intermediateFlagSchemeProjection R M q (he.gapSteps univ t)) := by
  rw [Function.bijective_iff_existsUnique]
  intro a
  -- Regard every intermediate lift as a flag over the same R-algebra A.
  let y (t) : Over.mk (Spec.algebraMap R A) ⟶
      flagScheme R M (q ∘ (he.gapSteps univ t).entries) :=
    Over.homMk (a t).left (by
      rw [← intermediateFlagScheme_hom_toSpec R M q (he.gapSteps univ t),
        ← Category.assoc, Over.w]
      simpa only [Over.mk_hom] using Over.w x)
  have h := (flagSchemeHomEquiv x).existsUnique_restrict_gapSteps he
    (fun t ↦ flagSchemeHomEquiv (y t))
    (fun t ↦ toSubmodule_flagSchemeHomEquiv_retain q x _ (y t) (Over.w (a t)))
  -- Translate the equations for restrictions into equations over Spec R.
  rw [(flagSchemeHomEquiv (R := R) (A := A) (M := M) (q := q)).bijective.existsUnique_iff] at h
  simp only [← flagSchemeHomEquiv_comp_flagSchemeForget, Equiv.apply_eq_iff_eq] at h
  obtain ⟨b, ⟨hx, hy⟩, unique⟩ := h
  refine ⟨Over.homMk b.left (congrArg Over.Hom.left hx), funext fun t ↦ ?_, ?_⟩
  · apply Over.OverMorphism.ext
    simpa only [Over.comp_left, Over.homMk_left, intermediateFlagSchemeProjection_left, y] using
      congrArg Over.Hom.left (hy t)
  intro c hc
  have hc' : c.left ≫ (flagSchemeForget R M q he.monotone).left = x.left := Over.w c
  let z : Over.mk (Spec.algebraMap R A) ⟶ flagScheme R M q :=
    Over.homMk c.left (by
      rw [← Over.w (flagSchemeForget R M q he.monotone), ← Category.assoc, hc', Over.w])
  have hz : z = b := by
    refine unique z ⟨Over.OverMorphism.ext hc', fun t ↦ Over.OverMorphism.ext ?_⟩
    simpa only [z, y, Over.comp_left, Over.homMk_left, intermediateFlagSchemeProjection_left] using
      congrArg Over.Hom.left (congrFun hc t)
  apply Over.OverMorphism.ext
  simpa only [z, Over.homMk_left] using congrArg Over.Hom.left hz

end Points

/-- For a module over a commutative ring, keeping the retained steps and filling one gap
at a time exhibits the original flag scheme as a product over the retained flag scheme. -/
def flagSchemeRefinementFanIsLimit (he : StrictMono e) :
    IsLimit (flagSchemeRefinementFan R M q he.monotone (he.gapSteps univ)) := by
  apply Fan.isLimitOfAffinePoints
  intro B b
  induction b using Scheme.affinePointOver_induction (flagScheme R M (q ∘ e)).hom with
  | over A a ha =>
    simpa only [flagSchemeRefinementFan, Fan.mk_pt, fan_mk_proj, Over.homMk_left] using
      bijective_comp_intermediateFlagSchemeProjection q (Over.homMk a ha) he

end TauCeti.AlgebraicGeometry.FlagRefinement

open TauCeti.AlgebraicGeometry.FlagRefinement

namespace AlgebraicGeometry.Scheme.Modules

/-- The projections to the flags filling each gap separately exhibit the original flag
bundle as a product over the retained flag bundle, for any quasi-coherent sheaf. -/
def flagBundleRefinementFanIsLimit {X : Scheme.{u}} (E : X.Modules) [E.IsQuasicoherent]
    (q : Fin n → ℕ) (he : StrictMono e) :
    IsLimit (E.flagBundleRefinementFan q he.monotone (he.gapSteps univ)) := by
  have : IsIso (Pi.lift (E.flagBundleRefinementFan q he.monotone (he.gapSteps univ)).proj) :=
    (E.isIso_piLift_flagBundleRefinementFan_proj_iff q he.monotone (he.gapSteps univ)).mpr
      fun U ↦ ⟨flagSchemeRefinementFanIsLimit Γ(X, U.val) Γ(E, U.val) q he⟩
  exact Fan.isLimitOfIsIsoPiLift _

end AlgebraicGeometry.Scheme.Modules

end
