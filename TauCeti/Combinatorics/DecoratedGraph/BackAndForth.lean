/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.DecoratedGraph.Encoding
public import TauCeti.Combinatorics.DecoratedGraph.Rado
public import Mathlib.ModelTheory.PartialEquiv
import TauCeti.Data.ZMod.Cast

/-!
# Uniqueness and homogeneity of countable Rado decorated graphs

A Rado decorated graph realizes every extension request: every finite configuration of decorations
around a new vertex. Read through the relational encoding of decorated graphs, this says that every
finite partial isomorphism from a decorated graph (satisfying the reciprocity law when `ℓ = 2`) into
a Rado graph extends to any further point of its source, which is Mathlib's notion of an extension
pair. The back-and-forth argument then shows that any two countable Rado graphs are isomorphic, and
more precisely that every finite partial isomorphism between them extends to an isomorphism. In
particular a countable Rado graph is homogeneous: every finite partial isomorphism of it extends to
an automorphism.

## Main results

* `TauCeti.DecoratedGraph.isExtensionPair_of_isRado`: every decorated graph, at `ℓ = 2` with the
  reciprocity law, forms an extension pair with a Rado graph.
* `TauCeti.DecoratedGraph.exists_equiv_extending_of_isRado`: every finitely generated partial
  equivalence between two countable Rado graphs lies below an equivalence of the encoded structures.
* `TauCeti.DecoratedGraph.exists_iso_extending_of_isRado`: an injective map from a finite set of
  vertices of a countable Rado graph to another that preserves all decorations among them extends to
  an isomorphism.
* `TauCeti.DecoratedGraph.nonempty_iso_of_isRado`: any two countable Rado graphs are isomorphic.

## References

* P. Koymans and C. Pagano, *Two-step nilpotent extensions are not anabelian*, Math. Z. **306**
  (2024), art. 31, Theorems 2.6 and 3.8.
-/

public section

namespace TauCeti

namespace DecoratedGraph

open FirstOrder Language Structure Substructure

variable {ℓ : ℕ} [Fact ℓ.Prime] {L : LogNormalization ℓ} {V W U : Type*}
  {level : V → ℕ} {level' : W → ℕ} {levelU : U → ℕ}

/-! ### One-point extensions -/

section OnePoint

variable {Φ : DecoratedGraph ℓ L V level} {Ψ : DecoratedGraph ℓ L U levelU}

/-- The extension request over a finite set `T` of vertices of `Φ` that describes a vertex `u` of
`Ψ` over the vertices `p t` of `Ψ`, which carry the same decorations as the vertices `t ∈ T`. -/
private def requestOver (hΨ : ℓ = 2 → Ψ.IsReciprocity) (T : Finset V) (p : T → U)
    (hp : SameDecorations Φ Ψ (↑) p) (u : U) (hu : ∀ t, p t ≠ u) : Request Φ T where
  n := levelU u
  one_le := Ψ.level_pos u
  gen := Ψ.gen u
  fromOne := Ψ.labelOne u
  fromTwo := Ψ.labelTwo u
  out t := ((Ψ.label u (p t)).val : ZMod (ℓ ^ min (levelU u) (level t)))
  inc t := ((Ψ.label (p t) u).val : ZMod (ℓ ^ min (level t) (levelU u)))
  fromOne_eq h := Ψ.labelOne_eq u h
  cast_fromTwo_eq_one_iff h2 := by
    rw [Ψ.cast_labelTwo_of_eq_two h2]
    split_ifs with h <;> simp [h]
  reciprocity h2 t := by
    have h2dvd {k : ℕ} (hk : 0 < k) : 2 ∣ ℓ ^ k := by
      subst h2
      exact dvd_pow_self 2 hk.ne'
    have hrec := (isReciprocity_def Ψ).1 (hΨ h2) u (p t) (hu t).symm
    rw [ZMod.cast_natCast (h2dvd (lt_min (Ψ.level_pos u) (Φ.level_pos t))),
      ZMod.cast_natCast (h2dvd (lt_min (Φ.level_pos t) (Ψ.level_pos u))),
      ZMod.cast_eq_val (Φ.labelTwo t), ZMod.cast_eq_val (Ψ.labelTwo u), hp.val_labelTwo_eq t]
    simp only [ZMod.cast_eq_val] at hrec
    rw [hrec]
    ring

/-- A vertex `v` realizing `requestOver` carries the decorations of `u` over those of the `p t`:
the maps sending `none` to `v` and `u`, and `some t` to `t` and `p t`, carry the same
decorations. -/
private theorem sameDecorations_option_elim {hΨ : ℓ = 2 → Ψ.IsReciprocity} {T : Finset V}
    {p : T → U} {hp : SameDecorations Φ Ψ (↑) p} {u : U} {hu : ∀ t, p t ≠ u} {v : V}
    (hv : (requestOver hΨ T p hp u hu).IsRealizedBy v 1) :
    SameDecorations Φ Ψ (fun o : Option T => o.elim v (↑)) (fun o => o.elim u p) := by
  have hl : level v = levelU u := hv.level_eq
  have hpow : ℓ ^ level v = ℓ ^ levelU u := by rw [hl]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro (_ | t)
    exacts [hl, hp.level_eq t]
  · rintro (_ | t)
    exacts [ZMod.val_eq_val_of_cast_eq hpow hv.cast_gen_eq, hp.val_gen_eq t]
  · rintro (_ | t)
    exacts [ZMod.val_eq_val_of_cast_eq hpow hv.cast_labelOne_eq, hp.val_labelOne_eq t]
  · rintro (_ | t)
    exacts [ZMod.val_eq_val_of_cast_eq hpow hv.cast_labelTwo_eq, hp.val_labelTwo_eq t]
  · rintro (_ | t) (_ | t')
    · simp
    · have h := hv.cast_label_out_eq t'
      rw [Units.val_one, ZMod.cast_one (pow_dvd_pow ℓ (min_le_left _ _)), one_mul] at h
      exact (ZMod.val_eq_val_of_cast_eq (by rw [hl]; rfl) h).trans
        (ZMod.val_natCast_of_lt (by rw [hp.level_eq t']; exact ZMod.val_lt _))
    · exact (ZMod.val_eq_val_of_cast_eq (by rw [hl]; rfl) (hv.cast_label_inc_eq t)).trans
        (ZMod.val_natCast_of_lt (by rw [hp.level_eq t]; exact ZMod.val_lt _))
    · exact hp.val_label_eq t t'

/-- **Rado graphs are targets of extension pairs.** Let `Φ` be Rado and `Ψ` any decorated graph,
satisfying the reciprocity law at `ℓ = 2`. Every finite partial isomorphism from `Ψ` to `Φ` extends
to any further vertex of `Ψ`. -/
theorem isExtensionPair_of_isRado (hΦ : Φ.IsRado) (Ψ : DecoratedGraph ℓ L U levelU)
    (hΨ : ℓ = 2 → Ψ.IsReciprocity) :
    @IsExtensionPair (language ℓ) U V Ψ.toStructure Φ.toStructure := by
  classical
  let := Ψ.toStructure
  let := Φ.toStructure
  rw [isExtensionPair_iff_exists_embedding_closure_singleton_sup]
  intro S hS f u
  by_cases hu : u ∈ S
  · exact ⟨f.comp (inclusion (sup_le (closure_le.2 (Set.singleton_subset_iff.2 hu)) le_rfl)),
      rfl⟩
  have hmem (x : U) : x ∈ closure (language ℓ) {u} ⊔ S ↔ x = u ∨ x ∈ S := by
    rw [← closure_eq S, ← Substructure.closure_union, mem_closure_iff_of_isRelational, closure_eq]
    rfl
  -- The finite image `T` of `f` and its parametrization `p` by the domain of `f`.
  have hfin : (Set.range f).Finite := @Set.finite_range _ _ f hS.finite
  let T := hfin.toFinset
  let k (t : T) : S := (Equiv.ofInjective f f.injective).symm ⟨t, hfin.mem_toFinset.1 t.property⟩
  let p (t : T) : U := k t
  have hp : SameDecorations Φ Ψ ((↑) : T → V) p := by
    have e : ((↑) : T → V) = f.toHom ∘ k := funext fun t => by
      simp [k, Equiv.apply_ofInjective_symm]
    rw [e]
    exact (sameDecorations_of_hom f.toHom (Substructure.subtype S)).comp k
  have hpu (t : T) : p t ≠ u := fun h => hu (h ▸ (k t).property)
  -- The decorations of `u` over the domain form an extension request over `T`; realize it by `v`.
  obtain ⟨v, hv⟩ := ((isRado_def Φ).1 hΦ).2 T (requestOver hΨ T p hp u hpu)
  -- The extension: send the points of `S` to `T` along `f`, and `u` to `v`.
  let c (x : (closure (language ℓ) {u} ⊔ S : (language ℓ).Substructure U)) : Option T :=
    if h : (x : U) ∈ S then some ⟨f ⟨x, h⟩, hfin.mem_toFinset.2 ⟨_, rfl⟩⟩ else none
  have hval : ⇑(Substructure.subtype (closure (language ℓ) {u} ⊔ S)) =
      (fun o : Option T => o.elim u p) ∘ c := by
    funext x
    by_cases h : (x : U) ∈ S
    · simp [c, h, p, k, Equiv.ofInjective_symm_apply]
    · simp only [Substructure.coe_subtype, Function.comp_apply, c, h, ↓reduceDIte,
        Option.elim_none]
      exact ((hmem x).1 x.property).resolve_right h
  have hdec : SameDecorations Φ Ψ ((fun o : Option T => o.elim v (↑)) ∘ c)
      (Substructure.subtype (closure (language ℓ) {u} ⊔ S)) := by
    rw [hval]
    exact (sameDecorations_option_elim hv).comp c
  have hinj : Function.Injective ((fun o : Option T => o.elim v (↑)) ∘ c) := by
    intro x y hxy
    apply Subtype.ext
    by_cases hx : (x : U) ∈ S <;> by_cases hy : (y : U) ∈ S <;>
      simp only [Function.comp_apply, c, hx, hy, dite_true, dite_false, Option.elim_some,
        Option.elim_none] at hxy
    · exact congrArg (fun z : S => (z : U)) (f.injective hxy)
    · exact absurd (hfin.mem_toFinset.2 ⟨_, hxy⟩) hv.notMem
    · exact absurd (hfin.mem_toFinset.2 ⟨_, hxy.symm⟩) hv.notMem
    · rw [((hmem x).1 x.property).resolve_right hx, ((hmem y).1 y.property).resolve_right hy]
  refine ⟨hdec.toEmbedding hinj, ?_⟩
  ext x
  simp [c, x.property]

end OnePoint

/-! ### Back and forth -/

/-- **Finite partial isomorphisms between countable Rado graphs extend to equivalences.** Every
finitely generated partial equivalence `g` between the encodings of two countable Rado graphs `Φ`
and `Ψ` lies below some equivalence of the encoded structures. With `Ψ = Φ` this is the homogeneity
of a countable Rado graph. -/
theorem exists_equiv_extending_of_isRado [Countable V] [Countable W]
    {Φ : DecoratedGraph ℓ L V level} {Ψ : DecoratedGraph ℓ L W level'} (hΦ : Φ.IsRado)
    (hΨ : Ψ.IsRado) (g : @FGEquiv (language ℓ) V W Φ.toStructure Ψ.toStructure) :
    ∃ e : @Language.Equiv (language ℓ) V W Φ.toStructure Ψ.toStructure,
      @LE.le _ (@PartialEquiv.instLE (language ℓ) V W Φ.toStructure Ψ.toStructure) g.val
        (@Embedding.toPartialEquiv (language ℓ) V W Φ.toStructure Ψ.toStructure
          (@Language.Equiv.toEmbedding (language ℓ) V W Φ.toStructure Ψ.toStructure e)) :=
  let := Φ.toStructure
  let := Ψ.toStructure
  equiv_between_cg cg_of_countable cg_of_countable g
    (isExtensionPair_of_isRado hΨ Φ ((isRado_def Φ).1 hΦ).1)
    (isExtensionPair_of_isRado hΦ Ψ ((isRado_def Ψ).1 hΨ).1)

/-- **Finite partial isomorphisms between countable Rado graphs extend to isomorphisms.** If `φ` is
an injective map from a finite set `S` of vertices of `Φ` to the vertices of `Ψ` that preserves
levels, units and all labels at and among the points of `S`, then some isomorphism `Φ ≅ Ψ` agrees
with `φ` on `S`. With `Ψ = Φ` this is the homogeneity of a countable Rado graph. -/
theorem exists_iso_extending_of_isRado [Countable V] [Countable W]
    {Φ : DecoratedGraph ℓ L V level} {Ψ : DecoratedGraph ℓ L W level'} (hΦ : Φ.IsRado)
    (hΨ : Ψ.IsRado) {S : Set V} (hS : S.Finite) {φ : S → W} (hφ : Function.Injective φ)
    (h : SameDecorations Ψ Φ φ (↑)) : ∃ e : Iso Φ Ψ, ∀ s : S, e s = φ s := by
  let := Φ.toStructure
  let := Ψ.toStructure
  have hmem (x : V) : x ∈ closure (language ℓ) S ↔ x ∈ S :=
    mem_closure_iff_of_isRelational _ S x
  -- The finite partial isomorphism defined by `φ`, on the substructure with carrier `S`.
  let k (x : closure (language ℓ) S) : S := ⟨x, (hmem x).1 x.property⟩
  have hk : SameDecorations Ψ Φ (φ ∘ k) (Substructure.subtype (closure (language ℓ) S)) :=
    h.comp k
  have hinj : Function.Injective (φ ∘ k) := fun x y hxy =>
    Subtype.ext (congrArg Subtype.val (hφ hxy) :)
  let F := hk.toEmbedding hinj
  let g : (language ℓ).FGEquiv V W := ⟨⟨_, _, F.equivRange⟩, fg_closure hS⟩
  obtain ⟨f, hf⟩ := exists_equiv_extending_of_isRado hΦ hΨ g
  refine ⟨Iso.toLanguageEquiv.symm f, fun s => ?_⟩
  have h1 := DFunLike.congr_fun (PartialEquiv.subtype_toEquiv_inclusion hf)
    ⟨s, (hmem s).2 s.property⟩
  simp only [Embedding.comp_apply, coe_subtype, Language.Equiv.coe_toEmbedding] at h1
  -- Both sides unfold to the underlying maps: `f` on the domain `⊤` of its partial equivalence, and
  -- `F` on the range of `F`.
  have e1 : (f.toEmbedding.toPartialEquiv.toEquiv (inclusion (PartialEquiv.dom_le_dom hf)
      ⟨s, (hmem s).2 s.property⟩) : W) = f s := rfl
  have e2 : (g.val.toEquiv ⟨s, (hmem s).2 s.property⟩ : W) = F ⟨s, (hmem s).2 s.property⟩ := rfl
  rw [e1, e2, SameDecorations.coe_toEmbedding] at h1
  rw [Iso.toLanguageEquiv_symm_apply]
  exact h1

/-- **Any two countable Rado decorated graphs are isomorphic.** -/
theorem nonempty_iso_of_isRado [Countable V] [Countable W] {Φ : DecoratedGraph ℓ L V level}
    {Ψ : DecoratedGraph ℓ L W level'} (hΦ : Φ.IsRado) (hΨ : Ψ.IsRado) : Nonempty (Iso Φ Ψ) := by
  obtain ⟨e, -⟩ := exists_iso_extending_of_isRado hΦ hΨ Set.finite_empty (φ := isEmptyElim)
    (fun x => isEmptyElim x) ⟨isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim⟩
  exact ⟨e⟩

end DecoratedGraph

end TauCeti
