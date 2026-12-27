/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupAction.Orbit.Basic
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Grp.WordMap
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import TauCeti.AlgebraicGeometry.GroupAction.Orbit.Dimension
import TauCeti.AlgebraicGeometry.GroupAction.Orbit.Extremal
import TauCeti.CategoryTheory.Limits.MorphismProperty
import TauCeti.GroupTheory.FreeGroup.Basic

/-!
# Homomorphisms from compatible families of tuples

Let `H` be a group scheme of finite type over an algebraically closed field `k`, and let a group
scheme `G` of finite type act on `H` by group automorphisms. The main example is the action of `G`
on itself by conjugation, or the action of the identity component of `H` on `H`.

Let `z` give, for each finite tuple `δ` in a group `Γ`, a tuple `z δ` of rational points of `H`
with a closed `G`-orbit. Let `z` be compatible with words: if the entries of a tuple `δ'` are words
in the entries of `δ`, then `z δ'` lies in the closure of the orbit of the same words in `z δ`. In
the application to a pseudocharacter, its value at `δ` is a rational point of the quotient of `Hⁿ`
by `G`, and `z δ` is a point of the closed orbit in the fibre.

Under these hypotheses, `TauCeti.SchemeAction.exists_monoidHom_mem_orbitClosure` constructs a
homomorphism `ρ : Γ →* H(k)`. For each tuple `δ`, the point `z δ` lies in the closure of the orbit
of `ρ ∘ δ`.

## Proof

Take an extremal tuple `δ`. By `TauCeti.SchemeAction.exists_forall_existsUnique_comp_eq`, the point
`g = z δ` extends in exactly one way to a point `(g, e)` in the orbit of `z (δ, ε)`, for each tuple
`ε`. The value `ρ σ` is the entry `e` for the one-entry tuple `ε = σ`. The unique
extensions are compatible with words, so `e = ρ ∘ ε`, and `ρ` is multiplicative.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. **31** (2018), Proposition 11.7.
* J. Quast, *Deformations of G-valued pseudocharacters*, Theorem 3.7, Claims A–C.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry

namespace TauCeti.SchemeAction

universe u v

variable {k : Type u} [Field k]

private theorem locallyOfFiniteType_pow {H : Over (Spec (.of k))} [LocallyOfFiniteType H.hom]
    (n : ℕ) : LocallyOfFiniteType (∏ᶜ fun _ : Fin n ↦ H).hom :=
  -- Instance search does not find this for a class of morphisms such as `@LocallyOfFiniteType`.
  have := Over.isClosedUnderFiniteProducts @LocallyOfFiniteType (X := Spec (.of k))
  (MorphismProperty.overObj @LocallyOfFiniteType).prop_product (f := fun _ : Fin n ↦ H) fun _ ↦ ‹_›

private theorem compactSpace_pow {H : Over (Spec (.of k))} [CompactSpace H.left] (n : ℕ) :
    CompactSpace (∏ᶜ fun _ : Fin n ↦ H).left :=
  have := Over.isClosedUnderFiniteProducts @QuasiCompact (X := Spec (.of k))
  (quasiCompact_iff_compactSpace (f := (∏ᶜ fun _ : Fin n ↦ H).hom)).mp <|
    (MorphismProperty.overObj @QuasiCompact).prop_product (f := fun _ : Fin n ↦ H) fun _ ↦
      (quasiCompact_iff_compactSpace (f := H.hom)).mpr ‹_›

variable (G H : Over (Spec (.of k))) [GrpObj G] [GrpObj H] [ModObj G H]

/-- The action on a power in each factor. It is local, because a power can have other actions. -/
noncomputable local instance modObjPow (n : ℕ) : ModObj G (∏ᶜ fun _ : Fin n ↦ H) :=
  ModObj.pi _

variable {G H} {Γ : Type v}
  (z : ∀ {n : ℕ}, (Fin n → Γ) → (𝟙_ (Over (Spec (.of k))) ⟶ ∏ᶜ fun _ : Fin n ↦ H))

/-- The words that keep the first `n` entries of a tuple with `n + m` entries. -/
private def keep (n m : ℕ) (i : Fin n) : FreeGroup (Fin (n + m)) := .of (Fin.castAdd m i)

variable (G) in
/-- A tuple `δ` is extremal if, for each tuple `ε`, the point of `δ` has exactly one extension in
the orbit of the point of `(δ, ε)`, and each rational point of `G` that fixes the point of `δ` fixes
this extension. -/
private def IsExtremal {n : ℕ} (δ : Fin n → Γ) : Prop :=
  ∀ (m : ℕ) (ε : Fin m → Γ), ∃ x : 𝟙_ (Over (Spec (.of k))) ⟶ ∏ᶜ fun _ : Fin (n + m) ↦ H,
    (x ≫ GrpObj.wordMap H (keep n m) = z δ ∧
      (∃ g : 𝟙_ (Over (Spec (.of k))) ⟶ G, g • z (Fin.append δ ε) = x) ∧
      ∀ f : 𝟙_ (Over (Spec (.of k))) ⟶ G, f • z δ = z δ → f • x = x) ∧
    ∀ (y : 𝟙_ (Over (Spec (.of k))) ⟶ ∏ᶜ fun _ : Fin (n + m) ↦ H)
      (g : 𝟙_ (Over (Spec (.of k))) ⟶ G),
      y ≫ GrpObj.wordMap H (keep n m) = z δ →
      g • z (Fin.append δ ε) = y → y = x

section Exists

variable [Group Γ] [IsAlgClosed k] [LocallyOfFiniteType G.hom] [CompactSpace G.left]
  [LocallyOfFiniteType H.hom] [CompactSpace H.left]

private theorem exists_isExtremal
    (hG : ∀ (T : Over (Spec (.of k))) (g : T ⟶ G) (a b : T ⟶ H), g • (a * b) = g • a * g • b)
    (hword : ∀ {n m : ℕ} (δ : Fin n → Γ) (w : Fin m → FreeGroup (Fin n))
      (a : (𝟙_ (Over (Spec (.of k)))).left),
      (z fun j ↦ FreeGroup.lift δ (w j)).left a ∈ orbitClosure G (z δ ≫ GrpObj.wordMap H w)) :
    ∃ (n : ℕ) (δ : Fin n → Γ), IsExtremal G z δ := by
  have := locallyOfFiniteType_pow (H := H)
  have := compactSpace_pow (H := H)
  obtain ⟨⟨n, δ⟩, key⟩ := exists_forall_existsUnique_comp_eq G
    (fun c : Σ n, Fin n → Γ ↦ ∏ᶜ fun _ : Fin c.1 ↦ H) (fun c ↦ z c.2)
  refine ⟨n, δ, fun m ε ↦ ?_⟩
  have := GrpObj.isModHom_wordMap hG (keep n m)
  have hmem := hword (Fin.append δ ε) (keep n m) (IsLocalRing.closedPoint k)
  simp only [keep, FreeGroup.lift_apply_of, Fin.append_left] at hmem
  obtain ⟨⟨x, ⟨hx, g, hg⟩, hu⟩, hstab⟩ :=
    key ⟨n + m, Fin.append δ ε⟩ (GrpObj.wordMap H (keep n m)) _ hmem
  refine ⟨x, ⟨hx, ⟨g, hg⟩, fun f hf ↦ ?_⟩, fun y g hy hg ↦ hu y ⟨hy, g, hg⟩⟩
  subst hg
  exact hstab g hx f hf

end Exists

variable {z} {n : ℕ} {δ : Fin n → Γ}

/-- The extension of the point of an extremal tuple by the entries of `ε`. -/
private noncomputable def IsExtremal.extend (h : IsExtremal G z δ) {m : ℕ} (ε : Fin m → Γ) :
    𝟙_ (Over (Spec (.of k))) ⟶ ∏ᶜ fun _ : Fin (n + m) ↦ H :=
  (h m ε).choose

/-- The new entries of the extension. -/
private noncomputable def IsExtremal.entry (h : IsExtremal G z δ) {m : ℕ} (ε : Fin m → Γ)
    (j : Fin m) : 𝟙_ (Over (Spec (.of k))) ⟶ H :=
  h.extend ε ≫ Pi.π _ (Fin.natAdd n j)

private theorem IsExtremal.extend_comp (h : IsExtremal G z δ) {m : ℕ} (ε : Fin m → Γ) :
    h.extend ε ≫ GrpObj.wordMap H (keep n m) = z δ :=
  (h m ε).choose_spec.1.1

/-- The extension lies in the orbit of the point of `(δ, ε)`. -/
private theorem IsExtremal.exists_smul_eq_extend (h : IsExtremal G z δ) {m : ℕ} (ε : Fin m → Γ) :
    ∃ g : 𝟙_ (Over (Spec (.of k))) ⟶ G, g • z (Fin.append δ ε) = h.extend ε :=
  (h m ε).choose_spec.1.2.1

/-- A rational point of `G` that fixes the point of `δ` fixes the extension. -/
private theorem IsExtremal.smul_extend (h : IsExtremal G z δ) {m : ℕ} (ε : Fin m → Γ)
    {f : 𝟙_ (Over (Spec (.of k))) ⟶ G} (hf : f • z δ = z δ) : f • h.extend ε = h.extend ε :=
  (h m ε).choose_spec.1.2.2 f hf

/-- A translate of the point of `(δ, ε)` above the point of `δ` is the extension. -/
private theorem IsExtremal.eq_extend (h : IsExtremal G z δ) {m : ℕ} (ε : Fin m → Γ)
    {y : 𝟙_ (Over (Spec (.of k))) ⟶ ∏ᶜ fun _ : Fin (n + m) ↦ H}
    (hy : y ≫ GrpObj.wordMap H (keep n m) = z δ) {g : 𝟙_ (Over (Spec (.of k))) ⟶ G}
    (hg : g • z (Fin.append δ ε) = y) : y = h.extend ε :=
  (h m ε).choose_spec.2 y g hy hg

/-- A rational point of `G` that fixes the point of `δ` fixes the new entries. -/
private theorem IsExtremal.smul_entry (h : IsExtremal G z δ) {m : ℕ} (ε : Fin m → Γ) (j : Fin m)
    {f : 𝟙_ (Over (Spec (.of k))) ⟶ G} (hf : f • z δ = z δ) : f • h.entry ε j = h.entry ε j := by
  have := ModObj.isModHom_pi_π (M := G) (fun _ : Fin (n + m) ↦ H) (Fin.natAdd n j)
  rw [IsExtremal.entry, ← IsModHom.map_smul, h.smul_extend ε hf]

private theorem IsExtremal.extend_eq_lift (h : IsExtremal G z δ) {m : ℕ} (ε : Fin m → Γ) :
    h.extend ε = Pi.lift (Fin.append (fun i ↦ z δ ≫ Pi.π _ i) (h.entry ε)) := by
  refine Pi.hom_ext _ _ (Fin.addCases (fun i ↦ ?_) fun i ↦ ?_)
  · rw [Pi.lift_comp_π, Fin.append_left, ← h.extend_comp ε, Category.assoc, GrpObj.wordMap_π, keep,
      FreeGroup.lift_apply_of]
  · rw [Pi.lift_comp_π, Fin.append_right, IsExtremal.entry]

section Extend

variable [Group Γ] [IsAlgClosed k] [LocallyOfFiniteType G.hom] [CompactSpace G.left]
  [LocallyOfFiniteType H.hom] [CompactSpace H.left]

variable (hG : ∀ (T : Over (Spec (.of k))) (g : T ⟶ G) (a b : T ⟶ H), g • (a * b) = g • a * g • b)
  (hz : ∀ {n : ℕ} (δ : Fin n → Γ), IsClosed (orbit G (z δ)))
  (hword : ∀ {n m : ℕ} (δ : Fin n → Γ) (w : Fin m → FreeGroup (Fin n))
    (a : (𝟙_ (Over (Spec (.of k)))).left),
    (z fun j ↦ FreeGroup.lift δ (w j)).left a ∈ orbitClosure G (z δ ≫ GrpObj.wordMap H w))

include hG hz hword

/-- Let `x` be a translate of the point of `τ` such that each rational point of `G` that fixes the
point of `δ` fixes `x`. If the words `w` send `τ` to `(δ, σ)` and `x` to a point above the point of
`δ`, then they send `x` to the extension by `σ`. -/
private theorem IsExtremal.comp_wordMap_eq_extend (h : IsExtremal G z δ)
    {l : ℕ} (τ : Fin l → Γ) (σ : Γ) (w : Fin (n + 1) → FreeGroup (Fin l))
    (x : 𝟙_ (Over (Spec (.of k))) ⟶ ∏ᶜ fun _ : Fin l ↦ H)
    (hx : ∃ g : 𝟙_ (Over (Spec (.of k))) ⟶ G, g • z τ = x)
    (hfix : ∀ f : 𝟙_ (Over (Spec (.of k))) ⟶ G, f • z δ = z δ → f • x = x)
    (hτ : (fun j ↦ FreeGroup.lift τ (w j)) = Fin.append δ fun _ ↦ σ)
    (hw : (x ≫ GrpObj.wordMap H w) ≫ GrpObj.wordMap H (keep n 1) = z δ) :
    x ≫ GrpObj.wordMap H w = h.extend fun _ : Fin 1 ↦ σ := by
  have := locallyOfFiniteType_pow (H := H)
  have := compactSpace_pow (H := H)
  have := GrpObj.isModHom_wordMap hG w
  have := GrpObj.isModHom_wordMap hG (keep n 1)
  have hy := hword τ w (IsLocalRing.closedPoint k)
  obtain ⟨g₀, rfl⟩ := hx
  rw [hτ, ← orbitClosure_smul G g₀, ← IsModHom.map_smul] at hy
  obtain ⟨g, hg⟩ := exists_smul_eq_of_topologicalKrullDim_orbit_le G (GrpObj.wordMap H (keep n 1))
    _ _ (by rw [hw]; exact hz δ)
    (topologicalKrullDim_orbit_le_of_forall_smul_eq G _ _ fun f hf ↦ by
      rw [← IsModHom.map_smul, hfix f (by rwa [hw] at hf)]) hy
  exact h.eq_extend _ hw hg

/-- The entry for a word in the entries of `ε` is the word in the entries for `ε`. -/
private theorem IsExtremal.entry_freeGroup_lift (h : IsExtremal G z δ)
    {m : ℕ} (ε : Fin m → Γ) (v : FreeGroup (Fin m)) :
    h.entry (fun _ : Fin 1 ↦ FreeGroup.lift ε v) 0 = FreeGroup.lift (h.entry ε) v := by
  let w : Fin (n + 1) → FreeGroup (Fin (n + m)) :=
    Fin.append (keep n m) fun _ ↦ FreeGroup.map (Fin.natAdd n) v
  have hτ : (fun j ↦ FreeGroup.lift (Fin.append δ ε) (w j)) =
      Fin.append δ fun _ ↦ FreeGroup.lift ε v :=
    funext <| Fin.addCases (fun i ↦ by simp [w, keep]) fun i ↦ by
      simp only [w, Fin.append_right, FreeGroup.lift_map, Function.comp_def]
  have hw : (h.extend ε ≫ GrpObj.wordMap H w) ≫ GrpObj.wordMap H (keep n 1) = z δ := by
    rw [← h.extend_comp ε]
    refine Pi.hom_ext _ _ fun i ↦ ?_
    simp only [Category.assoc, GrpObj.wordMap_π, keep, w, FreeGroup.lift_apply_of, Fin.append_left]
  rw [IsExtremal.entry, ← h.comp_wordMap_eq_extend hG hz hword (Fin.append δ ε) _ w (h.extend ε)
    (h.exists_smul_eq_extend ε) (fun _ ↦ h.smul_extend ε) hτ hw, h.extend_eq_lift,
    GrpObj.lift_comp_wordMap, Pi.lift_comp_π]
  simp only [w, Fin.append_right, FreeGroup.lift_map, Function.comp_def]

/-- The entry `i` of the point of an extremal tuple `δ` is the entry for `δ i`. -/
private theorem IsExtremal.point_π (h : IsExtremal G z δ)
    (i : Fin n) : z δ ≫ Pi.π _ i = h.entry (fun _ : Fin 1 ↦ δ i) 0 := by
  let w : Fin (n + 1) → FreeGroup (Fin n) := Fin.append .of fun _ ↦ .of i
  have hτ : (fun j ↦ FreeGroup.lift δ (w j)) = Fin.append δ fun _ ↦ δ i :=
    funext <| Fin.addCases (fun i ↦ by simp [w]) fun i ↦ by simp [w]
  have hw : (z δ ≫ GrpObj.wordMap H w) ≫ GrpObj.wordMap H (keep n 1) = z δ := by
    refine Pi.hom_ext _ _ fun j ↦ ?_
    simp only [Category.assoc, GrpObj.wordMap_π, keep, w, FreeGroup.lift_apply_of, Fin.append_left]
  rw [IsExtremal.entry, ← h.comp_wordMap_eq_extend hG hz hword δ _ w (z δ) ⟨1, one_smul _ _⟩
    (fun _ hf ↦ hf) hτ hw, Category.assoc, GrpObj.wordMap_π]
  simp only [w, Fin.append_right, FreeGroup.lift_apply_of]

omit hG hz hword

/-- **Reconstruction of a homomorphism.** Let `G` act on `H` by group automorphisms. For each finite
tuple `δ` in `Γ`, let `z δ` be a tuple of rational points of `H` with a closed orbit. If the entries
of a tuple `δ'` are words in the entries of `δ`, let `z δ'` lie in the closure of the orbit of the
same words in `z δ`. Then there is a homomorphism `ρ : Γ →* H(k)` such that each `z δ` lies in the
closure of the orbit of `ρ ∘ δ`. For some tuple `δ`, the point `z δ` is `ρ ∘ δ`, and each
rational point of `G` that fixes `z δ` fixes all values of `ρ`. -/
theorem exists_monoidHom_mem_orbitClosure
    (z : ∀ {n : ℕ}, (Fin n → Γ) → (𝟙_ (Over (Spec (.of k))) ⟶ ∏ᶜ fun _ : Fin n ↦ H))
    (hG : ∀ (T : Over (Spec (.of k))) (g : T ⟶ G) (a b : T ⟶ H), g • (a * b) = g • a * g • b)
    (hz : ∀ {n : ℕ} (δ : Fin n → Γ), IsClosed (orbit G (z δ)))
    (hword : ∀ {n m : ℕ} (δ : Fin n → Γ) (w : Fin m → FreeGroup (Fin n))
      (a : (𝟙_ (Over (Spec (.of k)))).left),
      (z fun j ↦ FreeGroup.lift δ (w j)).left a ∈ orbitClosure G (z δ ≫ GrpObj.wordMap H w)) :
    ∃ ρ : Γ →* (𝟙_ (Over (Spec (.of k))) ⟶ H),
      (∀ {n : ℕ} (δ : Fin n → Γ) (a : (𝟙_ (Over (Spec (.of k)))).left),
        (z δ).left a ∈ orbitClosure G (Pi.lift fun i ↦ ρ (δ i))) ∧
      ∃ (n : ℕ) (δ : Fin n → Γ), z δ = Pi.lift (fun i ↦ ρ (δ i)) ∧
        ∀ g : 𝟙_ (Over (Spec (.of k))) ⟶ G, g • z δ = z δ → ∀ σ, g • ρ σ = ρ σ := by
  obtain ⟨n, δ, h⟩ := exists_isExtremal z hG hword
  have hof {m : ℕ} (ε : Fin m → Γ) (j : Fin m) : h.entry (fun _ : Fin 1 ↦ ε j) 0 = h.entry ε j := by
    simpa only [FreeGroup.lift_apply_of] using h.entry_freeGroup_lift hG hz hword ε (.of j)
  let ρ : Γ →* (𝟙_ (Over (Spec (.of k))) ⟶ H) :=
    .mk' (fun σ ↦ h.entry (fun _ : Fin 1 ↦ σ) 0) fun σ τ ↦ by
    have hm := h.entry_freeGroup_lift hG hz hword ![σ, τ] (.of 0 * .of 1)
    simp only [map_mul, FreeGroup.lift_apply_of] at hm
    exact hm.trans (congrArg₂ _ (hof ![σ, τ] 0).symm (hof ![σ, τ] 1).symm)
  have hρ (σ : Γ) : ρ σ = h.entry (fun _ : Fin 1 ↦ σ) 0 := rfl
  refine ⟨ρ, fun {m} ε a ↦ ?_, n, δ, ?_, fun g hg σ ↦ ?_⟩
  · -- Forget the first `n` entries of the extension by `ε`.
    let w (j : Fin m) : FreeGroup (Fin (n + m)) := .of (Fin.natAdd n j)
    have := GrpObj.isModHom_wordMap hG w
    have hm := hword (Fin.append δ ε) w a
    obtain ⟨g, hg⟩ := h.exists_smul_eq_extend ε
    have hw : h.extend ε ≫ GrpObj.wordMap H w = Pi.lift fun i ↦ ρ (ε i) := by
      refine Pi.hom_ext _ _ fun j ↦ ?_
      rw [Category.assoc, GrpObj.wordMap_π, Pi.lift_comp_π, FreeGroup.lift_apply_of, hρ, hof ε j,
        IsExtremal.entry]
    rw [← orbitClosure_smul G g, ← IsModHom.map_smul, hg, hw] at hm
    simpa only [w, FreeGroup.lift_apply_of, Fin.append_right] using hm
  · refine Pi.hom_ext _ _ fun i ↦ ?_
    rw [Pi.lift_comp_π, hρ, h.point_π hG hz hword i]
  · rw [hρ, h.smul_entry _ _ hg]

end Extend

end TauCeti.SchemeAction
