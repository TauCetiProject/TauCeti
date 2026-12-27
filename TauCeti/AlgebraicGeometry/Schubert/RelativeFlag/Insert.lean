/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.Schubert.RelativeFlag.Classified
import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Incidence
import TauCeti.AlgebraicGeometry.Schubert.RelativeFlag.Product

/-!
# Inserting a quotient into a flag

Let `E` be a quasi-coherent module on a scheme `X`, let `q` be a list of ranks, and let `Fl(q)` be
the bundle of flags of quotients of `E` of ranks `q`. Forgetting the `i`th quotient is a morphism to
the bundle of flags without the `i`th rank. A morphism `G` to that bundle lifts to `Fl(q)` once a
quotient of rank `q i` is given that lies between the quotients of `G` before and after place `i`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.exists_comp_flagBundleForget_eq_and_comp_flagBundleπ_eq`:
  the lift of `G` whose `i`th quotient is the given one.
* `AlgebraicGeometry.Scheme.Modules.flagBundle_hom_ext_succAbove`: a morphism to the flag bundle is
  determined by the flag without the `i`th quotient and by the `i`th quotient.
-/

public section

open CategoryTheory TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X T : Scheme.{u}} {E : X.Modules} [E.IsQuasicoherent] {n : ℕ} {q : Fin (n + 1) → ℕ}
  {i : Fin (n + 1)} {g : T ⟶ X}

/-- Let `f` be the family of morphisms to Grassmannians whose member `i` classifies `u` and whose
other members are the steps of `G`. If `u` lies between the quotients classified by `G` before and
after `i`, then the quotients classified by `f` are nested. -/
private theorem exists_comp_eq_of_succAbove {G : T ⟶ E.flagBundle (q ∘ i.succAbove)}
    (hG : G ≫ E.flagBundleToBase (q ∘ i.succAbove) = g)
    {Q : FiniteLocallyFreeSheaf T} (u : (pullback g).obj E ⟶ Q.obj) [Epi u]
    (hk : ∀ x, Q.rank x = q i)
    (hlt : ∀ j, i.succAbove j < i → ∃ s, g.grassmannianClassifiedQuotientπ
      (G ≫ E.flagBundleπ (q ∘ i.succAbove) j)
        (by rw [Category.assoc, flagBundleπ_toBase, hG]) ≫ s = u)
    (hgt : ∀ j, i < i.succAbove j → ∃ s, u ≫ s = g.grassmannianClassifiedQuotientπ
      (G ≫ E.flagBundleπ (q ∘ i.succAbove) j)
        (by rw [Category.assoc, flagBundleπ_toBase, hG]))
    {f : ∀ l, T ⟶ E.grassmannian (q l)} (hf : ∀ l, f l ≫ E.grassmannianToBase (q l) = g)
    (fi : f i = u.grassmannianClassifyingHom hk)
    (fs : ∀ j, f (i.succAbove j) = G ≫ E.flagBundleπ (q ∘ i.succAbove) j) :
    ∀ l m, l ≤ m → ∃ s, g.grassmannianClassifiedQuotientπ (f l) (hf l) ≫ s =
      g.grassmannianClassifiedQuotientπ (f m) (hf m) := by
  have hG' (j) : (G ≫ E.flagBundleπ (q ∘ i.succAbove) j) ≫ E.grassmannianToBase _ = g := by
    rw [Category.assoc, flagBundleπ_toBase, hG]
  -- it is enough to compare quotients that `f l` and `f m` classify
  have key {l m} {P P' : FiniteLocallyFreeSheaf T} (p : (pullback g).obj E ⟶ P.obj) [Epi p]
      (hp : ∀ x, P.rank x = q l) (p' : (pullback g).obj E ⟶ P'.obj) [Epi p']
      (hp' : ∀ x, P'.rank x = q m) (hl : f l = p.grassmannianClassifyingHom hp)
      (hm : f m = p'.grassmannianClassifyingHom hp') (h : ∃ r, p ≫ r = p') :
      ∀ hfl hfm, ∃ s, g.grassmannianClassifiedQuotientπ (f l) hfl ≫ s =
        g.grassmannianClassifiedQuotientπ (f m) hfm := by
    rw [hl, hm]
    intro _ _
    rwa [← Hom.grassmannianIncidenceMap_eq_zero_iff,
      Hom.grassmannianIncidenceMap_grassmannianClassifyingHom_eq_zero_iff]
  have hs (j) : f (i.succAbove j) =
      (g.grassmannianClassifiedQuotientπ _ (hG' j)).grassmannianClassifyingHom
        (g.rank_grassmannianClassifiedQuotient _ _) := by
    rw [fs, Hom.grassmannianClassifyingHom_grassmannianClassifiedQuotientπ]
  refine (Fin.forall_iff_succAbove i).2 ⟨(Fin.forall_iff_succAbove i).2 ⟨fun _ ↦
    ⟨𝟙 _, Category.comp_id _⟩, fun m him ↦ ?_⟩, fun l ↦ (Fin.forall_iff_succAbove i).2
      ⟨fun hli ↦ ?_, fun m hlm ↦ ?_⟩⟩
  · -- from `u` to a later step of `G`
    exact key u hk _ _ fi (hs m) (hgt m (lt_of_le_of_ne him (Fin.ne_succAbove _ m))) _ _
  · -- from an earlier step of `G` to `u`
    exact key _ _ u hk (hs l) fi (hlt l (lt_of_le_of_ne hli (Fin.succAbove_ne _ l))) _ _
  · -- between two steps of `G`
    exact key _ _ _ _ (hs l) (hs m) (g.exists_grassmannianClassifiedQuotientπ_comp_eq G hG
      (Fin.succAbove_le_succAbove_iff.1 hlm)) _ _

/-- **Inserting a quotient into a flag.** Let a morphism `G` to the flag bundle without the `i`th
step lie over `g`, and let `u` be a quotient of `g^* E` of rank `q i` that lies between the
quotients classified by `G` before and after `i`. Then `G` lifts to the flag bundle, with `u` as the
`i`th quotient. -/
theorem exists_comp_flagBundleForget_eq_and_comp_flagBundleπ_eq
    (G : T ⟶ E.flagBundle (q ∘ i.succAbove))
    (hG : G ≫ E.flagBundleToBase (q ∘ i.succAbove) = g)
    {Q : FiniteLocallyFreeSheaf T} (u : (pullback g).obj E ⟶ Q.obj) [Epi u]
    (hk : ∀ x, Q.rank x = q i)
    (hlt : ∀ j, i.succAbove j < i → ∃ s, g.grassmannianClassifiedQuotientπ
      (G ≫ E.flagBundleπ (q ∘ i.succAbove) j)
        (by rw [Category.assoc, flagBundleπ_toBase, hG]) ≫ s = u)
    (hgt : ∀ j, i < i.succAbove j → ∃ s, u ≫ s = g.grassmannianClassifiedQuotientπ
      (G ≫ E.flagBundleπ (q ∘ i.succAbove) j)
        (by rw [Category.assoc, flagBundleπ_toBase, hG])) :
    ∃ F : T ⟶ E.flagBundle q,
      F ≫ E.flagBundleForget q (Fin.strictMono_succAbove i).monotone = G ∧
      F ≫ E.flagBundleπ q i = u.grassmannianClassifyingHom hk := by
  have hG' (j) : (G ≫ E.flagBundleπ (q ∘ i.succAbove) j) ≫ E.grassmannianToBase _ = g := by
    rw [Category.assoc, flagBundleπ_toBase, hG]
  let f : ∀ l, T ⟶ E.grassmannian (q l) := i.insertNth (α := fun l ↦ T ⟶ E.grassmannian (q l))
    (u.grassmannianClassifyingHom hk) fun j ↦ G ≫ E.flagBundleπ (q ∘ i.succAbove) j
  have fi : f i = u.grassmannianClassifyingHom hk := Fin.insertNth_apply_same _ _ _
  have fs (j) : f (i.succAbove j) = G ≫ E.flagBundleπ (q ∘ i.succAbove) j :=
    Fin.insertNth_apply_succAbove _ _ _ _
  have hf : ∀ l, f l ≫ E.grassmannianToBase (q l) = g := (Fin.forall_iff_succAbove i).2
    ⟨by rw [fi, Hom.grassmannianClassifyingHom_toBase], fun j ↦ by rw [fs]; exact hG' j⟩
  refine ⟨flagBundleClassifyingHom (fun l ↦ g.grassmannianClassifiedQuotientπ (f l) (hf l))
    (fun l ↦ g.rank_grassmannianClassifiedQuotient _ _)
    (exists_comp_eq_of_succAbove hG u hk hlt hgt hf fi fs), ?_, by simp [fi]⟩
  refine flagBundle_hom_ext_of_flagBundleπ (by
    rw [Category.assoc, flagBundleForget_toBase, flagBundleClassifyingHom_toBase, hG]) fun j ↦ ?_
  rw [Category.assoc, flagBundleForget_flagBundleπ, flagBundleClassifyingHom_flagBundleπ,
    Hom.grassmannianClassifyingHom_grassmannianClassifiedQuotientπ, fs]

/-- Two morphisms to a flag bundle agree if they agree after forgetting the `i`th quotient and have
the same `i`th quotient. -/
theorem flagBundle_hom_ext_succAbove {F F' : T ⟶ E.flagBundle q}
    (h : F ≫ E.flagBundleForget q (Fin.strictMono_succAbove i).monotone =
      F' ≫ E.flagBundleForget q (Fin.strictMono_succAbove i).monotone)
    (hi : F ≫ E.flagBundleπ q i = F' ≫ E.flagBundleπ q i) : F = F' := by
  refine flagBundle_hom_ext_of_flagBundleπ ?_ ((Fin.forall_iff_succAbove i).2 ⟨hi, fun l ↦ ?_⟩)
  · simpa only [Category.assoc, flagBundleForget_toBase] using
      congrArg (· ≫ E.flagBundleToBase (q ∘ i.succAbove)) h
  · simpa only [Category.assoc, flagBundleForget_flagBundleπ] using
      congrArg (· ≫ E.flagBundleπ (q ∘ i.succAbove) l) h

end AlgebraicGeometry.Scheme.Modules
