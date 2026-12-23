/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Persistence.Interval
public import Mathlib.Basic.ENNReal.Operations
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Basic.PEquiv
import TauCeti.CategoryTheory.Limits.Shapes.Products

/-!
# Interleavings of persistence modules and the interleaving distance

For `ε ≥ 0`, an `ε`-interleaving of two persistence modules `V` and `W` consists of families of
maps `φ_t : V_t → W_{t+ε}` and `ψ_t : W_t → V_{t+ε}`, natural in `t`, whose composites
`V_t → W_{t+ε} → V_{t+2ε}` and `W_t → V_{t+ε} → W_{t+2ε}` are the structure maps of `V` and `W`
(Oudot, *Persistence Theory*, Def 3.3, p. 52). The interleaving distance is the infimum of the `ε`
admitting an interleaving, valued in `ℝ≥0∞` and `⊤` when there is none. It is the distance in
which the stability theorems of persistence are stated: sublevel modules of functions at uniform
distance `δ` are `δ`-interleaved, and the isometry theorem identifies the interleaving distance of
`q`-tame modules with the bottleneck distance of their persistence diagrams
(Chazal–de Silva–Glisse–Oudot, *The Structure and Stability of Persistence Modules*).

The maps are stated pointwise, indexed by `t + ε`, so that no equality of objects of `ℝ` such as
`t + ε + ε = t + 2ε` is needed; composing interleavings inserts structure maps between indices
that are equal but not definitionally so.

## Main definitions

* `TauCeti.Interleaving V W ε`: the data of an `ε`-interleaving.
* `TauCeti.IsInterleaved V W ε`: `V` and `W` are `ε`-interleaved.
* `TauCeti.interleavingDist V W`: the interleaving distance.

## Main results

* `TauCeti.Interleaving.trans`: an `ε`-interleaving of `U` and `V` and a `δ`-interleaving of `V`
  and `W` compose to an `(ε + δ)`-interleaving of `U` and `W`
  (Chazal–de Silva–Glisse–Oudot, Prop 5.3, p. 82).
* `TauCeti.Interleaving.ofMonotone`: two monotone families `F`, `G` in a preorder with
  `F t ≤ G (t + ε)` and `G t ≤ F (t + ε)` give, after any functor to modules, `ε`-interleaved
  persistence modules; this is how filtrations that are nested up to a shift become interleaved.
* `TauCeti.isInterleaved_zero_iff`: two modules are `0`-interleaved if and only if they are
  isomorphic.
* `TauCeti.interleavingDist_triangle`, `TauCeti.interleavingDist_comm`,
  `TauCeti.interleavingDist_self`: the interleaving distance is an extended pseudometric, and
  `CategoryTheory.Iso.interleavingDist_congr` makes it invariant under isomorphism.
* `TauCeti.Interleaving.sigma`, `TauCeti.interleavingDist_sigma_le`: interleavings of the summands
  of two coproducts assemble into an interleaving of the coproducts, so the interleaving distance
  of the coproducts is at most the supremum of those of the summands.
* `TauCeti.IsInterleaved.sigma_of_pequiv`: coproducts are `ε`-interleaved along a partial
  bijection of their summands when matched summands are `ε`-interleaved and unmatched ones are
  `ε`-interleaved with zero.
* `TauCeti.isInterleaved_iff_map_eq_zero_of_isZero`: a module is `ε`-interleaved with a zero
  module if and only if all its structure maps across `2ε` vanish.
* `TauCeti.isInterleaved_intervalModule`: two interval modules are `ε`-interleaved by partial
  identities when every point of each interval lies strictly within `ε` of points of the other on
  both sides.
* `TauCeti.interleavingDist_intervalModule_Ico_of_isZero`: over a nontrivial ring, the interval
  module of `[a, b)` is at interleaving distance `(b - a) / 2` from a zero module, half the length
  of the bar, while `TauCeti.interleavingDist_intervalModule_Ici_of_isZero` puts the interval
  module of `[a, ∞)` at distance `⊤` from it.
-/

public section

noncomputable section

open CategoryTheory Limits
open scoped NNReal ENNReal

namespace TauCeti

variable {R : Type*} [Ring R]

/-- An `ε`-interleaving of the persistence modules `V` and `W`: maps `φ t : V_t → W_{t+ε}` and
`ψ t : W_t → V_{t+ε}`, natural in `t`, such that `ψ (t + ε) ∘ φ t` is the structure map
`V_t → V_{t+ε+ε}` and `φ (t + ε) ∘ ψ t` is the structure map `W_t → W_{t+ε+ε}`. -/
@[ext]
structure Interleaving (V W : PersistenceModule R) (ε : ℝ≥0) where
  /-- The maps `V_t → W_{t+ε}`. -/
  φ (t : ℝ) : V.obj t ⟶ W.obj (t + ε)
  /-- The maps `W_t → V_{t+ε}`. -/
  ψ (t : ℝ) : W.obj t ⟶ V.obj (t + ε)
  /-- The maps `φ` are natural in `t`. -/
  map_comp_φ {s t : ℝ} (f : s ⟶ t) :
    V.map f ≫ φ t = φ s ≫ W.map (homOfLE (by simpa using leOfHom f))
  /-- The maps `ψ` are natural in `t`. -/
  map_comp_ψ {s t : ℝ} (f : s ⟶ t) :
    W.map f ≫ ψ t = ψ s ≫ V.map (homOfLE (by simpa using leOfHom f))
  /-- Going from `V` to `W` and back is the structure map of `V` across `2ε`. -/
  φ_comp_ψ (t : ℝ) : φ t ≫ ψ (t + ε) = V.map (homOfLE (by simp [add_assoc]))
  /-- Going from `W` to `V` and back is the structure map of `W` across `2ε`. -/
  ψ_comp_φ (t : ℝ) : ψ t ≫ φ (t + ε) = W.map (homOfLE (by simp [add_assoc]))

attribute [reassoc] Interleaving.map_comp_φ Interleaving.map_comp_ψ Interleaving.φ_comp_ψ
  Interleaving.ψ_comp_φ

/-- Two persistence modules are `ε`-interleaved when an `ε`-interleaving of them exists. -/
def IsInterleaved (V W : PersistenceModule R) (ε : ℝ≥0) : Prop :=
  Nonempty (Interleaving V W ε)

/-- The interleaving distance: the infimum of the `ε` for which `V` and `W` are `ε`-interleaved,
and `⊤` when they are `ε`-interleaved for no `ε`. -/
def interleavingDist (V W : PersistenceModule R) : ℝ≥0∞ :=
  ⨅ (ε : ℝ≥0) (_ : IsInterleaved V W ε), (ε : ℝ≥0∞)

variable {U V W : PersistenceModule R} {ε δ : ℝ≥0}

namespace Interleaving

/-- The `ε`-interleaving of `W` and `V` obtained by exchanging the two families of maps. -/
@[expose, simps]
def symm (I : Interleaving V W ε) : Interleaving W V ε where
  φ := I.ψ
  ψ := I.φ
  map_comp_φ := I.map_comp_ψ
  map_comp_ψ := I.map_comp_φ
  φ_comp_ψ := I.ψ_comp_φ
  ψ_comp_φ := I.φ_comp_ψ

/-- An isomorphism of persistence modules is a `0`-interleaving: its components, followed by the
identifications `W_t → W_{t+0}` and `V_t → V_{t+0}`. -/
@[expose, simps]
def ofIso (e : V ≅ W) : Interleaving V W 0 where
  φ t := e.hom.app t ≫ W.map (homOfLE (by rw [NNReal.coe_zero, add_zero]))
  ψ t := e.inv.app t ≫ V.map (homOfLE (by rw [NNReal.coe_zero, add_zero]))
  map_comp_φ f := by
    simp only [NatTrans.naturality_assoc, Category.assoc, ← Functor.map_comp, homOfLE_comp]
    -- both sides end in a structure map `W_s → W_{t+0}`; morphisms of `ℝ` are unique
    congr 2
  map_comp_ψ f := by
    simp only [NatTrans.naturality_assoc, Category.assoc, ← Functor.map_comp, homOfLE_comp]
    congr 2
  φ_comp_ψ t := by
    simp only [Category.assoc, ← NatTrans.naturality_assoc, Iso.hom_inv_id_app_assoc,
      ← Functor.map_comp]
    -- two parallel structure maps of `V`; morphisms of `ℝ` are unique
    congr 1
  ψ_comp_φ t := by
    simp only [Category.assoc, ← NatTrans.naturality_assoc, Iso.inv_hom_id_app_assoc,
      ← Functor.map_comp]
    congr 1

/-- An `ε`-interleaving is a `δ`-interleaving for every `δ ≥ ε`: follow each map by the structure
map across `δ - ε`. -/
@[expose, simps]
def mono (I : Interleaving V W ε) (h : ε ≤ δ) : Interleaving V W δ where
  φ t := I.φ t ≫ W.map (homOfLE (by have := NNReal.coe_le_coe.2 h; linarith))
  ψ t := I.ψ t ≫ V.map (homOfLE (by have := NNReal.coe_le_coe.2 h; linarith))
  map_comp_φ f := by
    simp only [I.map_comp_φ_assoc, Category.assoc, ← Functor.map_comp, homOfLE_comp]
  map_comp_ψ f := by
    simp only [I.map_comp_ψ_assoc, Category.assoc, ← Functor.map_comp, homOfLE_comp]
  φ_comp_ψ t := by
    simp only [Category.assoc, I.map_comp_ψ_assoc, I.φ_comp_ψ_assoc, ← Functor.map_comp,
      homOfLE_comp]
  ψ_comp_φ t := by
    simp only [Category.assoc, I.map_comp_φ_assoc, I.ψ_comp_φ_assoc, ← Functor.map_comp,
      homOfLE_comp]

/-- **Composition of interleavings.** An `ε`-interleaving of `U` and `V` and a `δ`-interleaving of
`V` and `W` compose to an `(ε + δ)`-interleaving of `U` and `W`
(Chazal–de Silva–Glisse–Oudot, Prop 5.3, p. 82). -/
@[expose, simps]
def trans (I : Interleaving U V ε) (J : Interleaving V W δ) : Interleaving U W (ε + δ) where
  φ t := I.φ t ≫ J.φ (t + ε) ≫ W.map (homOfLE (le_of_eq (by push_cast; ring)))
  ψ t := J.ψ t ≫ I.ψ (t + δ) ≫ U.map (homOfLE (le_of_eq (by push_cast; ring)))
  map_comp_φ f := by
    simp only [I.map_comp_φ_assoc, J.map_comp_φ_assoc, Category.assoc, ← Functor.map_comp,
      homOfLE_comp]
  map_comp_ψ f := by
    simp only [J.map_comp_ψ_assoc, I.map_comp_ψ_assoc, Category.assoc, ← Functor.map_comp,
      homOfLE_comp]
  φ_comp_ψ t := by
    -- move the structure map of `W` past `J.ψ` and cancel `J`, then move the resulting
    -- structure map of `V` past `I.ψ` and cancel `I`
    simp only [Category.assoc, J.map_comp_ψ_assoc, J.φ_comp_ψ_assoc,
      homOfLE_comp, I.map_comp_ψ_assoc, I.φ_comp_ψ_assoc, ← Functor.map_comp]
  ψ_comp_φ t := by
    simp only [Category.assoc, I.map_comp_φ_assoc, I.ψ_comp_φ_assoc,
      homOfLE_comp, J.map_comp_φ_assoc, J.ψ_comp_φ_assoc, ← Functor.map_comp]

/-- A `0`-interleaving yields an isomorphism: its maps, followed by the identifications
`W_{t+0} → W_t` and `V_{t+0} → V_t`, are mutually inverse natural transformations. -/
@[expose, simps]
def isoOfZero (I : Interleaving V W 0) : V ≅ W where
  hom :=
    { app t := I.φ t ≫ W.map (homOfLE (by rw [NNReal.coe_zero, add_zero]))
      naturality _ _ f := by
        simp only [I.map_comp_φ_assoc, Category.assoc, ← Functor.map_comp, homOfLE_comp]
        -- both sides end in a structure map `W_{s+0} → W_t`; morphisms of `ℝ` are unique
        congr 2 }
  inv :=
    { app t := I.ψ t ≫ V.map (homOfLE (by rw [NNReal.coe_zero, add_zero]))
      naturality _ _ f := by
        simp only [I.map_comp_ψ_assoc, Category.assoc, ← Functor.map_comp, homOfLE_comp]
        congr 2 }
  hom_inv_id := by
    ext t : 2
    simp only [NatTrans.comp_app, NatTrans.id_app, Category.assoc, I.map_comp_ψ_assoc,
      I.φ_comp_ψ_assoc, ← Functor.map_comp, homOfLE_comp, homOfLE_refl,
      CategoryTheory.Functor.map_id]
  inv_hom_id := by
    ext t : 2
    simp only [NatTrans.comp_app, NatTrans.id_app, Category.assoc, I.map_comp_φ_assoc,
      I.ψ_comp_φ_assoc, ← Functor.map_comp, homOfLE_comp, homOfLE_refl,
      CategoryTheory.Functor.map_id]

/-- **Interleaved filtrations.** Let `F` and `G` be monotone families in a preorder `P` with
`F t ≤ G (t + ε)` and `G t ≤ F (t + ε)` for every `t`. For every functor `K` from `P` to modules,
the persistence modules `t ↦ K (F t)` and `t ↦ K (G t)` are `ε`-interleaved by the images under
`K` of these comparisons. -/
@[expose, simps]
def ofMonotone {P : Type*} [Preorder P] (K : P ⥤ ModuleCat.{0} R) {F G : ℝ → P}
    (hF : Monotone F) (hG : Monotone G) (hFG : ∀ t, F t ≤ G (t + ε))
    (hGF : ∀ t, G t ≤ F (t + ε)) :
    Interleaving (hF.functor ⋙ K) (hG.functor ⋙ K) ε where
  φ t := K.map (homOfLE (hFG t))
  ψ t := K.map (homOfLE (hGF t))
  -- each side is `K` applied to a composite of morphisms of `P`, which are unique
  map_comp_φ _ := by simp only [Functor.comp_map, ← K.map_comp]; congr 1
  map_comp_ψ _ := by simp only [Functor.comp_map, ← K.map_comp]; congr 1
  φ_comp_ψ _ := by simp only [Functor.comp_map, ← K.map_comp]; congr 1
  ψ_comp_φ _ := by simp only [Functor.comp_map, ← K.map_comp]; congr 1

section Coproduct

variable {ι : Type} {F G : ι → PersistenceModule R}

/-- **Coproducts of interleavings.** Interleavings `I j` of the summands `F j` and `G j`, with a
common parameter `ε`, give an `ε`-interleaving of the coproducts `∐ F` and `∐ G`, acting summand
by summand. -/
@[expose, simps]
def sigma (I : ∀ j, Interleaving (F j) (G j) ε) : Interleaving (∐ F) (∐ G) ε where
  φ t := (sigmaObjIso F t).hom ≫ Limits.Sigma.map (fun j ↦ (I j).φ t) ≫ (sigmaObjIso G (t + ε)).inv
  ψ t := (sigmaObjIso G t).hom ≫ Limits.Sigma.map (fun j ↦ (I j).ψ t) ≫ (sigmaObjIso F (t + ε)).inv
  map_comp_φ f := by
    rw [← cancel_epi (sigmaObjIso F _).inv]
    ext j : 1
    simp [← NatTrans.naturality_assoc, (I j).map_comp_φ_assoc]
  map_comp_ψ f := by
    rw [← cancel_epi (sigmaObjIso G _).inv]
    ext j : 1
    simp [← NatTrans.naturality_assoc, (I j).map_comp_ψ_assoc]
  φ_comp_ψ t := by
    rw [← cancel_epi (sigmaObjIso F _).inv]
    ext j : 1
    simp [(I j).φ_comp_ψ_assoc]
  ψ_comp_φ t := by
    rw [← cancel_epi (sigmaObjIso G _).inv]
    ext j : 1
    simp [(I j).ψ_comp_φ_assoc]

end Coproduct

end Interleaving

/-- Unfolding `IsInterleaved`. -/
theorem isInterleaved_iff : IsInterleaved V W ε ↔ Nonempty (Interleaving V W ε) := Iff.rfl

/-- An interleaving witnesses that two modules are interleaved. -/
theorem Interleaving.isInterleaved (I : Interleaving V W ε) : IsInterleaved V W ε := ⟨I⟩

/-- Being `ε`-interleaved is symmetric. -/
theorem IsInterleaved.symm (h : IsInterleaved V W ε) : IsInterleaved W V ε :=
  h.map Interleaving.symm

/-- Being `ε`-interleaved is symmetric. -/
theorem isInterleaved_comm : IsInterleaved V W ε ↔ IsInterleaved W V ε :=
  ⟨IsInterleaved.symm, IsInterleaved.symm⟩

/-- Being `ε`-interleaved is monotone in `ε`. -/
theorem IsInterleaved.mono (h : IsInterleaved V W ε) (hεδ : ε ≤ δ) : IsInterleaved V W δ :=
  h.map (·.mono hεδ)

/-- Interleavings compose, adding their parameters. -/
theorem IsInterleaved.trans (h₁ : IsInterleaved U V ε) (h₂ : IsInterleaved V W δ) :
    IsInterleaved U W (ε + δ) :=
  let ⟨I⟩ := h₁
  h₂.map I.trans

/-- Every persistence module is `ε`-interleaved with itself, for every `ε`. -/
@[simp]
theorem isInterleaved_self (V : PersistenceModule R) (ε : ℝ≥0) : IsInterleaved V V ε :=
  ((Interleaving.ofIso (Iso.refl V)).mono (zero_le : 0 ≤ ε)).isInterleaved

/-- Two persistence modules are `0`-interleaved if and only if they are isomorphic. -/
theorem isInterleaved_zero_iff : IsInterleaved V W 0 ↔ Nonempty (V ≅ W) :=
  ⟨Nonempty.map Interleaving.isoOfZero, Nonempty.map Interleaving.ofIso⟩

/-- A module is `ε`-interleaved with a zero module if and only if each of its structure maps
`V_t → V_{t+ε+ε}` vanishes. -/
theorem isInterleaved_iff_map_eq_zero_of_isZero (hW : IsZero W) :
    IsInterleaved V W ε ↔
      ∀ t : ℝ, V.map (homOfLE (by simp [add_assoc] : t ≤ t + ε + ε)) = 0 := by
  refine ⟨fun ⟨I⟩ t => ?_, fun h => ⟨?_⟩⟩
  · -- the structure map factors through `W_{t+ε} = 0`
    rw [← I.φ_comp_ψ t, (hW.obj (t + ε)).eq_zero_of_tgt (I.φ t), zero_comp]
  · exact
      { φ := fun _ => 0
        ψ := fun _ => 0
        map_comp_φ := fun _ => (hW.obj _).eq_of_tgt _ _
        map_comp_ψ := fun _ => (hW.obj _).eq_of_src _ _
        φ_comp_ψ := fun t => by rw [zero_comp, h t]
        ψ_comp_φ := fun _ => (hW.obj _).eq_of_src _ _ }

/-- An interleaving bounds the interleaving distance. -/
theorem IsInterleaved.interleavingDist_le (h : IsInterleaved V W ε) : interleavingDist V W ≤ ε :=
  iInf₂_le ε h

/-- A lower bound for the interleaving distance is a lower bound for every interleaving
parameter. -/
theorem le_interleavingDist_iff {r : ℝ≥0∞} :
    r ≤ interleavingDist V W ↔ ∀ ε : ℝ≥0, IsInterleaved V W ε → r ≤ ε :=
  le_iInf₂_iff

/-- The interleaving distance is below `r` exactly when the modules are `ε`-interleaved for some
`ε < r`. -/
theorem interleavingDist_lt_iff {r : ℝ≥0∞} :
    interleavingDist V W < r ↔ ∃ ε : ℝ≥0, IsInterleaved V W ε ∧ (ε : ℝ≥0∞) < r := by
  simp [interleavingDist, iInf_lt_iff]

/-- The interleaving distance is at most `r` exactly when the modules are `ε`-interleaved for every
`ε > r`. -/
theorem interleavingDist_le_iff {r : ℝ≥0∞} :
    interleavingDist V W ≤ r ↔ ∀ ε : ℝ≥0, r < ε → IsInterleaved V W ε := by
  refine ⟨fun h ε hε => ?_, fun h => le_of_forall_gt fun c hc => ?_⟩
  · obtain ⟨δ, hδ, hδε⟩ := interleavingDist_lt_iff.1 (h.trans_lt hε)
    exact hδ.mono (ENNReal.coe_le_coe.1 hδε.le)
  · obtain ⟨ε, hrε, hεc⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hc
    exact (h ε hrε).interleavingDist_le.trans_lt hεc

/-- A `0`-interleaving puts two modules at interleaving distance `0`. -/
theorem IsInterleaved.interleavingDist_eq_zero (h : IsInterleaved V W 0) :
    interleavingDist V W = 0 :=
  nonpos_iff_eq_zero.1 <| by simpa using h.interleavingDist_le

/-- The interleaving distance is `⊤` exactly when the modules are `ε`-interleaved for no `ε`. -/
theorem interleavingDist_eq_top_iff :
    interleavingDist V W = ⊤ ↔ ∀ ε : ℝ≥0, ¬IsInterleaved V W ε := by
  simp [interleavingDist]

/-- The interleaving distance is symmetric. -/
theorem interleavingDist_comm (V W : PersistenceModule R) :
    interleavingDist V W = interleavingDist W V := by
  simp only [interleavingDist, isInterleaved_comm]

/-- Every persistence module is at interleaving distance `0` from itself. -/
@[simp]
theorem interleavingDist_self (V : PersistenceModule R) : interleavingDist V V = 0 :=
  (isInterleaved_self V 0).interleavingDist_eq_zero

/-- **Triangle inequality** for the interleaving distance
(Chazal–de Silva–Glisse–Oudot, Prop 5.3, p. 82). -/
theorem interleavingDist_triangle (U V W : PersistenceModule R) :
    interleavingDist U W ≤ interleavingDist U V + interleavingDist V W := by
  simp only [interleavingDist, ENNReal.iInf_add, ENNReal.add_iInf]
  refine le_iInf₂ fun δ hδ => le_iInf₂ fun ε hε => ?_
  exact (hε.trans hδ).interleavingDist_le.trans_eq (ENNReal.coe_add ε δ)

section Coproduct

variable {ι : Type} {F G : ι → PersistenceModule R}

/-- Coproducts of modules that are `ε`-interleaved summand by summand are `ε`-interleaved. -/
theorem IsInterleaved.sigma (h : ∀ j, IsInterleaved (F j) (G j) ε) :
    IsInterleaved (∐ F) (∐ G) ε :=
  (Interleaving.sigma fun j ↦ (h j).some).isInterleaved

/-- The interleaving distance of two coproducts is at most the supremum of the interleaving
distances of their summands. -/
theorem interleavingDist_sigma_le (F G : ι → PersistenceModule R) :
    interleavingDist (∐ F) (∐ G) ≤ ⨆ j, interleavingDist (F j) (G j) :=
  interleavingDist_le_iff.2 fun _ hε ↦
    IsInterleaved.sigma fun j ↦ interleavingDist_le_iff.1
      (le_iSup (fun j ↦ interleavingDist (F j) (G j)) j) _ hε

/-- **Coproducts interleaved along a partial matching.** Let `σ` be a partial bijection between
the index types of two families of persistence modules. If matched summands are `ε`-interleaved and
every unmatched summand, of either family, is `ε`-interleaved with a zero module, then the
coproducts are `ε`-interleaved. -/
theorem IsInterleaved.sigma_of_pequiv {κ : Type} {G : κ → PersistenceModule R}
    {Z : PersistenceModule R} (hZ : IsZero Z) (σ : ι ≃. κ)
    (h : ∀ i k, σ i = some k → IsInterleaved (F i) (G k) ε)
    (hF : ∀ i, σ i = none → IsInterleaved (F i) Z ε)
    (hG : ∀ k, σ.symm k = none → IsInterleaved Z (G k) ε) :
    IsInterleaved (∐ F) (∐ G) ε := by
  classical
  -- extend both families by the zero module to the index type `ι ⊕ κ`
  let F₀ : ι ⊕ κ → PersistenceModule R := Sum.elim F fun _ ↦ Z
  let G₀ : ι ⊕ κ → PersistenceModule R := Sum.elim (fun _ ↦ Z) G
  -- the involution of `ι ⊕ κ` exchanging `inl i` and `inr k` when `σ i = some k`
  let π₀ : ι ⊕ κ → ι ⊕ κ :=
    Sum.elim (fun i ↦ (σ i).elim (.inl i) .inr) fun k ↦ (σ.symm k).elim (.inr k) .inl
  have hπ : Function.Involutive π₀ := by
    rintro (i | k)
    · cases hi : σ i with
      | none => simp [π₀, hi]
      | some k => simp [π₀, hi, σ.eq_some_iff.2 hi]
    · cases hk : σ.symm k with
      | none => simp [π₀, hk]
      | some i => simp [π₀, hk, σ.eq_some_iff.1 hk]
  -- after the involution, the summands of the two extended families are interleaved one by one
  have hmatch (x : ι ⊕ κ) : IsInterleaved (F₀ x) (G₀ (hπ.toPerm π₀ x)) ε := by
    rcases x with i | k
    · cases hi : σ i with
      | none => simpa [F₀, G₀, π₀, hi] using hF i hi
      | some k => simpa [F₀, G₀, π₀, hi] using h i k hi
    · cases hk : σ.symm k with
      | none => simpa [F₀, G₀, π₀, hk] using hG k hk
      | some i => simp [F₀, G₀, π₀, hk]
  -- the zero summands do not change the coproducts
  have eF : ∐ F ≅ ∐ F₀ :=
    Sigma.whiskerEquiv (g := fun a : Set.range (Sum.inl : ι → ι ⊕ κ) ↦ F₀ a.val)
        (Equiv.ofInjective Sum.inl Sum.inl_injective) (fun _ ↦ Iso.refl _) ≪≫
      Sigma.subtypeIsoOfIsInitial F₀ (· ∈ Set.range Sum.inl) fun x hx ↦ by
        rcases x with i | k
        · exact absurd ⟨i, rfl⟩ hx
        · exact hZ.isInitial
  have eG : ∐ G ≅ ∐ G₀ :=
    Sigma.whiskerEquiv (g := fun a : Set.range (Sum.inr : κ → ι ⊕ κ) ↦ G₀ a.val)
        (Equiv.ofInjective Sum.inr Sum.inr_injective) (fun _ ↦ Iso.refl _) ≪≫
      Sigma.subtypeIsoOfIsInitial G₀ (· ∈ Set.range Sum.inr) fun x hx ↦ by
        rcases x with i | k
        · exact hZ.isInitial
        · exact absurd ⟨k, rfl⟩ hx
  simpa using (Interleaving.ofIso eF).isInterleaved.trans ((IsInterleaved.sigma hmatch).trans
    (Interleaving.ofIso (Sigma.reindex (hπ.toPerm π₀) G₀ ≪≫ eG.symm)).isInterleaved)

end Coproduct

section IntervalModules

variable {R : Type} [Ring R] {I J : Set ℝ} {hI : I.OrdConnected} {hJ : J.OrdConnected}

/-- If every point of `I` lies less than `ε` after a point of `J` and every point of `J` lies less
than `ε` beyond a point of `I`, then `s ≤ t` with `s ∈ I` and `t + ε ∈ J` forces `t ∈ I` and
`s + ε ∈ J`; this makes the partial identities `I_s → J_{s+ε}` natural. -/
private theorem mem_and_add_mem_of_forall_exists (hI : I.OrdConnected) (hJ : J.OrdConnected)
    (h₁ : ∀ s ∈ I, ∃ t ∈ J, t < s + ε) (h₂ : ∀ s ∈ J, ∃ t ∈ I, s < t + ε) {s t : ℝ}
    (hst : s ≤ t) (hs : s ∈ I) (ht : t + ε ∈ J) : t ∈ I ∧ s + ε ∈ J := by
  obtain ⟨u, hu, htu⟩ := h₂ _ ht
  obtain ⟨v, hv, hvs⟩ := h₁ _ hs
  exact ⟨hI.out hs hu ⟨hst, by linarith⟩, hJ.out hv ht ⟨hvs.le, by linarith⟩⟩

/-- If every point of `I` lies strictly within `ε` of points of `J` on both sides, then `t ∈ I` and
`t + 2ε ∈ I` force `t + ε ∈ J`; this makes the composite partial identity
`I_t → J_{t+ε} → I_{t+2ε}` the structure map of `I`. -/
private theorem add_mem_of_forall_exists (hJ : J.OrdConnected)
    (h₁ : ∀ s ∈ I, ∃ t ∈ J, t < s + ε) (h₂ : ∀ s ∈ I, ∃ t ∈ J, s < t + ε) {t : ℝ}
    (ht : t ∈ I) (ht' : t + ε + ε ∈ I) : t + ε ∈ J := by
  obtain ⟨u, hu, hut⟩ := h₁ _ ht
  obtain ⟨v, hv, htv⟩ := h₂ _ ht'
  exact hJ.out hu hv ⟨hut.le, by linarith⟩

/-- **Interleaved interval modules.** The interval modules of order-connected sets `I` and `J` are
`ε`-interleaved by partial identities when each point of either set lies strictly within `ε` of
points of the other set on both sides: some point of the other set is below it plus `ε`, and some
point of the other set plus `ε` is above it. This holds as soon as the lower endpoints and the upper
endpoints of the two sets are less than `ε` apart. -/
theorem isInterleaved_intervalModule (hIJ : ∀ s ∈ I, ∃ t ∈ J, t < s + ε)
    (hJI : ∀ s ∈ J, ∃ t ∈ I, t < s + ε) (hIJ' : ∀ s ∈ I, ∃ t ∈ J, s < t + ε)
    (hJI' : ∀ s ∈ J, ∃ t ∈ I, s < t + ε) :
    IsInterleaved (intervalModule R I hI) (intervalModule R J hJ) ε :=
  ⟨{ φ t := intervalModuleFiberHom I J t (t + ε)
     ψ t := intervalModuleFiberHom J I t (t + ε)
     map_comp_φ {s t} f := by
       have h := mem_and_add_mem_of_forall_exists hI hJ hIJ hJI' (leOfHom f)
       rw [intervalModule_map_eq_fiberHom, intervalModule_map_eq_fiberHom,
         intervalModuleFiberHom_comp fun hs ht ↦ (h hs ht).1,
         intervalModuleFiberHom_comp fun hs ht ↦ (h hs ht).2]
     map_comp_ψ {s t} f := by
       have h := mem_and_add_mem_of_forall_exists hJ hI hJI hIJ' (leOfHom f)
       rw [intervalModule_map_eq_fiberHom, intervalModule_map_eq_fiberHom,
         intervalModuleFiberHom_comp fun hs ht ↦ (h hs ht).1,
         intervalModuleFiberHom_comp fun hs ht ↦ (h hs ht).2]
     φ_comp_ψ t := by
       rw [intervalModule_map_eq_fiberHom,
         intervalModuleFiberHom_comp (add_mem_of_forall_exists hJ hIJ hIJ')]
     ψ_comp_φ t := by
       rw [intervalModule_map_eq_fiberHom,
         intervalModuleFiberHom_comp (add_mem_of_forall_exists hI hJI hJI')] }⟩

end IntervalModules

section IntervalModule

variable {R : Type} [Ring R] [Nontrivial R] {I : Set ℝ} {hI : I.OrdConnected}

/-- An interval module over a nontrivial ring is `ε`-interleaved with a zero module if and only if
no two points of the interval are `2ε` apart. -/
theorem isInterleaved_intervalModule_iff_of_isZero {W : PersistenceModule R} (hW : IsZero W) :
    IsInterleaved (intervalModule R I hI) W ε ↔ ∀ t ∈ I, t + 2 * ε ∉ I := by
  rw [isInterleaved_iff_map_eq_zero_of_isZero hW]
  refine forall_congr' fun t => ⟨fun h ht hε => ?_, fun h => ?_⟩
  · exact intervalModule_map_ne_zero _ ht (by rwa [add_assoc, ← two_mul]) h
  · by_cases ht : t ∈ I
    · exact intervalModule_map_of_notMem_right _ (by rw [add_assoc, ← two_mul]; exact h ht)
    · exact intervalModule_map_of_notMem_left _ ht

/-- The interval module of `[a, b)` over a nontrivial ring is `ε`-interleaved with a zero module
if and only if the bar has length at most `2ε`. -/
theorem isInterleaved_intervalModule_Ico_iff_of_isZero {a b : ℝ} {W : PersistenceModule R}
    (hW : IsZero W) :
    IsInterleaved (intervalModule R (Set.Ico a b) Set.ordConnected_Ico) W ε ↔ b - a ≤ 2 * ε := by
  rw [isInterleaved_intervalModule_iff_of_isZero hW]
  refine ⟨fun h => ?_, fun h t ht hε => ?_⟩
  · by_contra hlt
    have hε := NNReal.coe_nonneg ε
    exact h a ⟨le_rfl, by linarith [not_le.1 hlt]⟩ ⟨by linarith, by linarith [not_le.1 hlt]⟩
  · linarith [ht.1, hε.2]

/-- **The interleaving distance of a bar from zero.** The interval module of `[a, b)` over a
nontrivial ring is at interleaving distance `(b - a) / 2` from a zero module. -/
theorem interleavingDist_intervalModule_Ico_of_isZero {a b : ℝ} {W : PersistenceModule R}
    (hW : IsZero W) :
    interleavingDist (intervalModule R (Set.Ico a b) Set.ordConnected_Ico) W =
      ENNReal.ofReal ((b - a) / 2) := by
  refine le_antisymm ?_ (le_interleavingDist_iff.2 fun ε hε => ?_)
  · refine (IsInterleaved.interleavingDist_le ((isInterleaved_intervalModule_Ico_iff_of_isZero
      (ε := Real.toNNReal ((b - a) / 2)) hW).2 ?_)).trans_eq ?_
    · rw [Real.coe_toNNReal']
      linarith [le_max_left ((b - a) / 2) 0]
    · exact ENNReal.ofNNReal_toNNReal _
  · rw [isInterleaved_intervalModule_Ico_iff_of_isZero hW] at hε
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (by linarith)

/-- The interval module of `[a, ∞)` over a nontrivial ring is at interleaving distance `⊤` from a
zero module: its essential class is never interleaved away. -/
theorem interleavingDist_intervalModule_Ici_of_isZero {a : ℝ} {W : PersistenceModule R}
    (hW : IsZero W) :
    interleavingDist (intervalModule R (Set.Ici a) Set.ordConnected_Ici) W = ⊤ := by
  refine interleavingDist_eq_top_iff.2 fun ε hε => ?_
  rw [isInterleaved_intervalModule_iff_of_isZero hW] at hε
  exact hε a le_rfl (by simp [Set.mem_Ici])

end IntervalModule

end TauCeti

namespace CategoryTheory.Iso

open TauCeti

variable {R : Type*} [Ring R]

/-- Isomorphic modules are at interleaving distance `0`. -/
theorem interleavingDist_eq_zero {V W : PersistenceModule R} (e : V ≅ W) :
    interleavingDist V W = 0 :=
  (isInterleaved_zero_iff.2 ⟨e⟩).interleavingDist_eq_zero

/-- Being `ε`-interleaved is invariant under isomorphism in both arguments. -/
theorem isInterleaved_congr {V W V' W' : PersistenceModule R} {ε : ℝ≥0} (e : V ≅ V')
    (e' : W ≅ W') : IsInterleaved V W ε ↔ IsInterleaved V' W' ε := by
  have key : ∀ {V W V' W' : PersistenceModule R}, (V ≅ V') → (W ≅ W') →
      IsInterleaved V W ε → IsInterleaved V' W' ε := fun e e' h => by
    simpa using ((Interleaving.ofIso e.symm).isInterleaved.trans h).trans
      (Interleaving.ofIso e').isInterleaved
  exact ⟨key e e', key e.symm e'.symm⟩

/-- The interleaving distance is invariant under isomorphism in both arguments. -/
theorem interleavingDist_congr {V W V' W' : PersistenceModule R} (e : V ≅ V') (e' : W ≅ W') :
    interleavingDist V W = interleavingDist V' W' := by
  simp only [interleavingDist, isInterleaved_congr e e']

end CategoryTheory.Iso
