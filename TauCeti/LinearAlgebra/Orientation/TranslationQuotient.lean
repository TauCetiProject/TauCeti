/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Orientation.Transverse
import TauCeti.LinearAlgebra.Basis.Exact
import TauCeti.LinearAlgebra.Dimension.RankNullity
import TauCeti.LinearAlgebra.Ray

/-!
# Orientations of quotients by a translation direction, and their sign at a breaking

The translations of the line act on the solutions of an autonomous equation on it, and the moduli
space of trajectories is the quotient. On tangent spaces this is a surjection `π : V → W` with
kernel the line spanned by the infinitesimal translation `v`. The convention `[v][W] = [V]`,
translation first, relates orientations of the two. This file defines the orientation `[v][W]` of
`V` (`Orientation.lineExtension`) and computes with it the sign with which a product of two moduli
spaces appears in the boundary of a third.

**A broken trajectory.** Let `A` and `B` be the tangent spaces of the parametrized solutions at two
trajectories that can be glued, `a` and `b` their infinitesimal translations, and
`π₁ : A → Q₁` and `π₂ : B → Q₂` the tangent maps to the quotients, oriented by `[a][Q₁] = [A]`
and `[b][Q₂] = [B]`. Linear gluing is an isomorphism `g : A × B ≃ P` onto the tangent space of the
parametrized solutions near the broken trajectory, oriented by `[A][B]`. The glued solutions are
translated by moving both pieces in the same direction, with infinitesimal translation `g (a, b)`,
so the quotient `q : P → Q` by that line is oriented by `[g (a, b)][Q] = [P]`. The remaining
combination of the two translations changes the length of the neck. If `a` and `b` are the
derivatives of moving the pieces towards the end at which the first piece lies, then
`ν = q (g (a, -b))` moves the two pieces apart: it lengthens the neck, and points out of the
compactified moduli space. (For trajectories running from `x` at `+∞` to `y` at `-∞`, the first
piece lies at `+∞`, and `a` and `b` are the negatives of the derivatives in the time variable.)
The quotient of `Q` by `ν` is `Q₁ × Q₂`, the tangent space of the broken stratum. Since

`[a][Q₁][b][Q₂] = (-1) ^ dim Q₁ [a][b][Q₁][Q₂]` and `[a][b] = -[a + b][a - b]`,

the orientation of `Q` is

`[Q] = (-1) ^ dim A [ν][Q₁][Q₂]`

(`Orientation.lineExtension_lineExtension_prod`). Hence the outward-first boundary orientation of
the broken stratum differs from its product orientation by `(-1) ^ dim A`
(`Orientation.transverse_eq_smul_map_prod_of_lineExtension_eq`). For Floer trajectories from `x` to
`z` and from `z` to `y`, cut out transversally, `dim A` is the index difference `|x| - |z|`.

The computation only uses the orientation of the pair of vectors `g (a, b)`, `g (a, -b)` in the
plane spanned by `g (a, 0)` and `g (0, b)`. The theorems are stated for any pair `g (γ a, δ b)`,
`g (α a, β b)` with the same orientation, `β γ < α δ`: the two pieces may be translated at
different speeds, and any outward combination of the translations may be used.

## Main definitions

* `Orientation.lineExtension`: the orientation `[v][W]` of `V`, for a surjection `V → W` with
  kernel the line spanned by `v`.

## Main results

* `Orientation.lineExtension_basis_orientation`: its value on bases.
* `Orientation.existsUnique_lineExtension_eq`: an orientation of `V` is `[v][W]` for a unique
  orientation of `W`; this is how a quotient by a translation is oriented.
* `Orientation.lineExtension_eq_units_smul`: rescaling `v` by `u` multiplies `[v][W]` by the sign
  of `u`.
* `Orientation.map_lineExtension`: naturality under isomorphisms.
* `Orientation.transverse_lineExtension`: with `v` as the first vector, `[v][W]` induces on a
  complementary hyperplane the orientation of `W`.
* `Orientation.lineExtension_lineExtension_prod`: the comparison of `[g (γ a, δ b)][ν][Q₁][Q₂]`
  with `[A][B]`.
* `Orientation.transverse_eq_smul_map_prod_of_lineExtension_eq`: the sign `(-1) ^ dim A` of the
  boundary orientation at a breaking.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Section 3.3 and Proposition 3.3 (the
  boundary orientation of the compactified moduli spaces of Floer trajectories).
-/

public section
noncomputable section

open Module

namespace Orientation

section LineExtension

variable {K V W : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
  {π : V →ₗ[K] W} {v : V} {n : ℕ}

/-- **The vector-first orientation of an extension by a line.** Let `π : V → W` be a surjection
whose kernel is the line spanned by a nonzero vector `v`. An orientation `o` of `W` orients `V`, in
the order `[v][W]`: if `v₁, …, vₙ` lift a positive basis of `W`, then `v, v₁, …, vₙ` is a positive
basis of `V` (`Orientation.lineExtension_basis_orientation`). It is the subspace-first orientation
`Orientation.shortExact` of `0 → K → V → W → 0`, where the first map is `c ↦ c • v`. -/
def lineExtension (hv : v ≠ 0) (hker : LinearMap.ker π = K ∙ v) (hπ : Function.Surjective π)
    (o : Orientation K W (Fin n)) (hW : finrank K W = n) : Orientation K V (Fin (n + 1)) :=
  reindex K V (finCongr (Nat.add_comm 1 n))
    (shortExact (f := LinearMap.toSpanSingleton K V v) (g := π)
      (LinearMap.ker_eq_bot.1 (LinearMap.ker_toSpanSingleton K hv))
      (LinearMap.exact_iff.2 (hker.trans (LinearMap.range_toSpanSingleton v).symm)) hπ
      (Basis.singleton (Fin 1) K).orientation o (finrank_self K) hW)

variable (hv : v ≠ 0) (hker : LinearMap.ker π = K ∙ v) (hπ : Function.Surjective π)
  (hW : finrank K W = n)

/-- The orientation `[v][W]` is the subspace-first orientation `Orientation.shortExact` of the
sequence `0 → K → V → W → 0` with first map `c ↦ c • v`, with its index type `Fin (1 + n)` recast
as `Fin (n + 1)`. -/
theorem lineExtension_def (hf : Function.Injective (LinearMap.toSpanSingleton K V v))
    (hfg : Function.Exact (LinearMap.toSpanSingleton K V v) π) (o : Orientation K W (Fin n)) :
    lineExtension hv hker hπ o hW = reindex K V (finCongr (Nat.add_comm 1 n))
      (shortExact hf hfg hπ (Basis.singleton (Fin 1) K).orientation o (finrank_self K) hW) := by
  rw [lineExtension]

/-- A basis `v, v₁, …, vₙ` of `V` whose last `n` vectors lift a basis `e` of `W` has the
orientation `[v][W]` built from the orientation of `e`. -/
theorem lineExtension_basis_orientation (e : Basis (Fin n) K W) (B : Basis (Fin (n + 1)) K V)
    (hB₀ : B 0 = v) (hB : ∀ i : Fin n, π (B i.succ) = e i) :
    lineExtension hv hker hπ e.orientation hW = B.orientation := by
  have hcast (i : Fin n) : Fin.cast (Nat.add_comm 1 n) (Fin.natAdd 1 i) = i.succ :=
    Fin.ext (by simp)
  have hcast₀ : Fin.cast (Nat.add_comm 1 n) (Fin.castAdd n (0 : Fin 1)) = 0 := Fin.ext (by simp)
  rw [lineExtension, shortExact_basis_orientation _ _ _ _ _ (Basis.singleton (Fin 1) K) e
      (B.reindex (finCongr (Nat.add_comm 1 n)).symm)
      (fun i ↦ by simp [Subsingleton.elim i 0, hcast₀, hB₀]) (fun j ↦ by simp [hcast, hB]),
    ← Basis.orientation_reindex]
  congr 1
  exact Basis.eq_of_apply_eq fun i ↦ by simp

/-- Reversing the orientation of the quotient reverses the orientation `[v][W]`. -/
@[simp]
theorem lineExtension_neg (o : Orientation K W (Fin n)) :
    lineExtension hv hker hπ (-o) hW = -lineExtension hv hker hπ o hW := by
  simp only [lineExtension, shortExact_neg_right, Orientation.reindex_neg]

/-- Scaling the orientation of the quotient by a unit scales the orientation `[v][W]`. -/
@[simp]
theorem lineExtension_units_smul (u : Kˣ) (o : Orientation K W (Fin n)) :
    lineExtension hv hker hπ (u • o) hW = u • lineExtension hv hker hπ o hW := by
  simp only [lineExtension, shortExact_units_smul_right, reindex_units_smul]

/-- The orientation `[v][W]` determines the orientation of the quotient `W`. -/
@[simp]
theorem lineExtension_inj {o o' : Orientation K W (Fin n)} :
    lineExtension hv hker hπ o hW = lineExtension hv hker hπ o' hW ↔ o = o' := by
  rw [lineExtension, lineExtension, (reindex K V (finCongr (Nat.add_comm 1 n))).injective.eq_iff,
    shortExact_inj_right]

/-- Every orientation of `V` is `[v][W]` for a unique orientation of the quotient `W`. -/
theorem existsUnique_lineExtension_eq (o : Orientation K V (Fin (n + 1))) :
    ∃! o' : Orientation K W (Fin n), lineExtension hv hker hπ o' hW = o := by
  refine existsUnique_of_exists_of_unique ?_ fun _ _ h h' ↦
    (lineExtension_inj hv hker hπ hW).1 (h.trans h'.symm)
  set e := finBasisOfFinrankEq K W hW
  choose s hs using fun i ↦ hπ (e i)
  obtain ⟨B, hB⟩ := Basis.exists_coe_eq_cons_lift hv hker e s hs
  have key := lineExtension_basis_orientation hv hker hπ hW e B (by simp [hB]) (by simp [hB, hs])
  rcases B.orientation_eq_or_eq_neg o with rfl | rfl
  · exact ⟨_, key⟩
  · exact ⟨-e.orientation, by rw [lineExtension_neg, key]⟩

/-- Replacing the vector `v` by `w = u • v` scales the orientation `[v][W]` by the unit `u`, that
is, by the sign of `u`. -/
theorem lineExtension_eq_units_smul {w : V} (hw : w ≠ 0) (hker' : LinearMap.ker π = K ∙ w)
    (u : Kˣ) (hwv : w = u • v) (o : Orientation K W (Fin n)) :
    lineExtension hw hker' hπ o hW = u • lineExtension hv hker hπ o hW := by
  have key (e : Basis (Fin n) K W) : lineExtension hw hker' hπ e.orientation hW =
      u • lineExtension hv hker hπ e.orientation hW := by
    choose s hs using fun i ↦ hπ (e i)
    obtain ⟨B, hB⟩ := Basis.exists_coe_eq_cons_lift hv hker e s hs
    rw [lineExtension_basis_orientation hv hker hπ hW e B (by simp [hB]) (by simp [hB, hs]),
      lineExtension_basis_orientation hw hker' hπ hW e (B.unitsSMul (Fin.cons u 1))
        (by simp [Basis.unitsSMul_apply, hB, hwv]) (by simp [Basis.unitsSMul_apply, hB, hs]),
      Basis.orientation_unitsSMul, Fin.prod_univ_succ]
    simp
  rcases (finBasisOfFinrankEq K W hW).orientation_eq_or_eq_neg o with rfl | rfl
  · exact key _
  · rw [lineExtension_neg, lineExtension_neg, key, Module.Ray.units_smul_neg]

/-- Reversing the vector `v` reverses the orientation `[v][W]`. -/
@[simp]
theorem lineExtension_neg_vector (hv' : -v ≠ 0) (hker' : LinearMap.ker π = K ∙ (-v))
    (o : Orientation K W (Fin n)) :
    lineExtension hv' hker' hπ o hW = -lineExtension (neg_ne_zero.1 hv')
      (hker'.trans (by rw [← Set.neg_singleton, Submodule.span_neg])) hπ o hW := by
  rw [lineExtension_eq_units_smul (neg_ne_zero.1 hv')
    (hker'.trans (by rw [← Set.neg_singleton, Submodule.span_neg])) hπ hW hv' hker' (-1)
    (by simp) o]
  simp

/-- Rescaling the vector `v` by a positive scalar does not change the orientation `[v][W]`. -/
@[simp]
theorem lineExtension_smul_vector_of_pos {c : K} (hc : 0 < c) (hv' : c • v ≠ 0)
    (hker' : LinearMap.ker π = K ∙ (c • v)) (o : Orientation K W (Fin n)) :
    lineExtension hv' hker' hπ o hW = lineExtension (right_ne_zero_of_smul hv')
      (hker'.trans (Submodule.span_singleton_smul_eq hc.ne'.isUnit v)) hπ o hW := by
  rw [lineExtension_eq_units_smul _ _ hπ hW hv' hker' (Units.mk0 c hc.ne') rfl o]
  exact Module.Ray.units_smul_of_pos _ hc _

/-- The orientation `[v][W]` is natural for isomorphisms: if `eV : V ≃ V'` and `eW : W ≃ W'`
commute with the surjections `π` and `π'`, then `eV` carries `[v][W]` to `[eV v][W']`, with `W'`
oriented through `eW`. -/
theorem map_lineExtension {V' W' : Type*} [AddCommGroup V'] [Module K V'] [AddCommGroup W']
    [Module K W'] [FiniteDimensional K W'] {π' : V' →ₗ[K] W'} (eV : V ≃ₗ[K] V') (eW : W ≃ₗ[K] W')
    (hv' : eV v ≠ 0) (hker' : LinearMap.ker π' = K ∙ eV v) (hπ' : Function.Surjective π')
    (h : π' ∘ₗ eV = eW ∘ₗ π) (o : Orientation K W (Fin n)) :
    map (Fin (n + 1)) eV (lineExtension hv hker hπ o hW) =
      lineExtension hv' hker' hπ' (map (Fin n) eW o) (eW.finrank_eq.symm.trans hW) := by
  rw [lineExtension, lineExtension, Orientation.map_reindex,
    map_shortExact _ _ hπ _ _
      (LinearMap.ker_eq_bot.1 (LinearMap.ker_toSpanSingleton K hv'))
      (LinearMap.exact_iff.2 (hker'.trans (LinearMap.range_toSpanSingleton _).symm)) hπ'
      (LinearEquiv.refl K K) eV eW (by ext; simp) h]
  simp

/-- **The hyperplane transverse to the vector.** Let `H` be a hyperplane of `V` not containing `v`.
Then `π` restricts to an isomorphism `e : H ≃ W`, and the orientation of `H` induced by `[v][W]`
with `v` as the first vector is that of `W`. -/
theorem transverse_lineExtension {H : Submodule K V} (hvH : v ∉ H) (e : H ≃ₗ[K] W)
    (he : ∀ x : H, e x = π x) (hV : finrank K V = n + 1) (hH : finrank K H = n)
    (o : Orientation K W (Fin n)) :
    (lineExtension hv hker hπ o hW).transverse hV hH hvH = map (Fin n) e.symm o := by
  have key (b : Basis (Fin n) K W) :
      (lineExtension hv hker hπ b.orientation hW).transverse hV hH hvH =
        map (Fin n) e.symm b.orientation := by
    rw [← Basis.orientation_map]
    refine (transverse_eq_orientation_iff _ hV hH hvH (b.map e.symm)
      (Basis.mkFinConsOfNotMem v (b.map e.symm) hvH hV)
      (Basis.coe_mkFinConsOfNotMem _ _ _ _)).2 (lineExtension_basis_orientation hv hker hπ hW b _
        (by simp) fun i ↦ ?_).symm
    simp [← he]
  rcases (finBasisOfFinrankEq K W hW).orientation_eq_or_eq_neg o with rfl | rfl
  · exact key _
  · rw [lineExtension_neg, transverse_neg, key, Orientation.map_neg]

end LineExtension

section Broken

variable {K A B P Q Q₁ Q₂ : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B] [AddCommGroup P] [Module K P]
  [AddCommGroup Q] [Module K Q] [AddCommGroup Q₁] [Module K Q₁] [AddCommGroup Q₂] [Module K Q₂]
  [FiniteDimensional K A] [FiniteDimensional K B] [FiniteDimensional K Q]
  [FiniteDimensional K Q₁] [FiniteDimensional K Q₂]
  {π₁ : A →ₗ[K] Q₁} {π₂ : B →ₗ[K] Q₂} {a : A} {b : B} {m n : ℕ} {α β γ δ : K}

omit [FiniteDimensional K Q] [FiniteDimensional K Q₁] [FiniteDimensional K Q₂] in
/-- If `a, s` is a basis of `A` and `b, t` a basis of `B`, then moving `b` to the front of the basis
`a, s, b, t` of `A × B` multiplies its orientation by `(-1) ^ (m + 1)`, for `m` the length
of `s`. -/
private theorem exists_basis_orientation_eq_smul_map_prod (g : (A × B) ≃ₗ[K] P)
    (BA : Basis (Fin (m + 1)) K A) (BB : Basis (Fin (n + 1)) K B) {s : Fin m → A} {t : Fin n → B}
    (hBA : ⇑BA = Fin.cons a s) (hBB : ⇑BB = Fin.cons b t) (hA : finrank K A = m + 1)
    (hB : finrank K B = n + 1) :
    ∃ C : Basis (Fin (m + n + 1 + 1)) K P,
      ⇑C = Fin.cons (g (0, b)) (Fin.cons (g (a, 0))
        (Fin.append (fun i ↦ g (s i, 0)) (fun j ↦ g (0, t j)))) ∧
      C.orientation = (-1 : Kˣ) ^ (m + 1) • reindex K P (finCongr (by omega))
        (map (Fin (m + 1 + (n + 1))) g (prod BA.orientation BB.orientation hA hB)) := by
  have h : m + 1 + n + 1 = m + n + 1 + 1 := by omega
  set i₀ : Fin (m + 1 + n + 1) := ⟨m + 1, by omega⟩
  refine ⟨((((BA.prod BB).reindex finSumFinEquiv).reindex i₀.cycleRange).map g).reindex
    (finCongr h), ?_, ?_⟩
  · have ha : (fun i ↦ ((Fin.cons a s : Fin (m + 1) → A) i, (0 : B))) =
        Fin.cons (a, 0) (fun i ↦ (s i, 0)) := by
      funext i
      induction i using Fin.cases <;> simp
    rw [Basis.coe_reindex, Basis.coe_map, Basis.coe_prod_reindex_finSumFinEquiv_cycleRange, hBA,
      hBB, ha, Fin.append_cons]
    funext i
    induction i using Fin.cases with
    | zero => simp
    | succ i =>
      have hi : (finCongr h).symm i.succ = (Fin.cast (Nat.add_right_comm m 1 n).symm i).succ := rfl
      rw [Function.comp_apply, hi, Function.comp_apply, Fin.cons_succ, Fin.cons_succ]
      induction i using Fin.cases with
      | zero => simp
      | succ i => induction i using Fin.addCases <;> simp
  · rw [Basis.orientation_reindex, Basis.orientation_map, Basis.orientation_reindex_cycleRange,
      ← prod_basis_orientation _ _ hA hB, Orientation.map_units_smul, reindex_units_smul]
    -- The index types `Fin (m + 1 + n + 1)` and `Fin (m + 1 + (n + 1))` agree by definition.
    rfl

/-- **The orientation of a quotient by translation at a breaking.** Let `A` and `B` be oriented as
`[a][Q₁]` and `[b][Q₂]`, where `a` and `b` span the kernels of `π₁ : A → Q₁` and `π₂ : B → Q₂`, and
let `g : A × B ≃ P`. Let `q : P → Q` be the quotient by the line of `g (γ a, δ b)`, and
`p : Q → Q₁ × Q₂` the map induced by `π₁` and `π₂`, whose kernel is the line of
`ν = q (g (α a, β b))`. If `β γ < α δ`, then the orientation `[g (γ a, δ b)][ν][Q₁][Q₂]` of `P` is
`(-1) ^ dim A` times the image of `[A][B]`, where `dim A = dim Q₁ + 1`. The case
`γ = δ = α = 1`, `β = -1` is that of a common translation and an outward vector `ν`. -/
theorem lineExtension_lineExtension_prod
    (ha : a ≠ 0) (hker₁ : LinearMap.ker π₁ = K ∙ a) (hπ₁ : Function.Surjective π₁)
    (hb : b ≠ 0) (hker₂ : LinearMap.ker π₂ = K ∙ b) (hπ₂ : Function.Surjective π₂)
    (g : (A × B) ≃ₗ[K] P) {q : P →ₗ[K] Q} {p : Q →ₗ[K] Q₁ × Q₂}
    (hpq : ∀ x, p (q (g x)) = (π₁ x.1, π₂ x.2)) (hc : g (γ • a, δ • b) ≠ 0)
    (hq : LinearMap.ker q = K ∙ g (γ • a, δ • b)) (hqs : Function.Surjective q)
    (hν : q (g (α • a, β • b)) ≠ 0) (hp : LinearMap.ker p = K ∙ q (g (α • a, β • b)))
    (hps : Function.Surjective p) (h : β * γ < α * δ)
    (o₁ : Orientation K Q₁ (Fin m)) (o₂ : Orientation K Q₂ (Fin n))
    (hm : finrank K Q₁ = m) (hn : finrank K Q₂ = n)
    (hA : finrank K A = m + 1) (hB : finrank K B = n + 1) (hQ : finrank K Q = m + n + 1) :
    lineExtension hc hq hqs (lineExtension hν hp hps (prod o₁ o₂ hm hn)
        (by rw [Module.finrank_prod, hm, hn])) hQ =
      (-1 : Kˣ) ^ (m + 1) • reindex K P (finCongr (by omega))
        (map (Fin (m + 1 + (n + 1))) g (prod (lineExtension ha hker₁ hπ₁ o₁ hm)
          (lineExtension hb hker₂ hπ₂ o₂ hn) hA hB)) := by
  have hmn : finrank K (Q₁ × Q₂) = m + n := by rw [Module.finrank_prod, hm, hn]
  -- It suffices to treat the orientations of bases `e₁` and `e₂`.
  suffices key : ∀ (e₁ : Basis (Fin m) K Q₁) (e₂ : Basis (Fin n) K Q₂),
      lineExtension hc hq hqs
          (lineExtension hν hp hps (prod e₁.orientation e₂.orientation hm hn) hmn) hQ =
        (-1 : Kˣ) ^ (m + 1) • reindex K P (finCongr (by omega))
          (map (Fin (m + 1 + (n + 1))) g (prod (lineExtension ha hker₁ hπ₁ e₁.orientation hm)
            (lineExtension hb hker₂ hπ₂ e₂.orientation hn) hA hB)) by
    rcases (finBasisOfFinrankEq K Q₁ hm).orientation_eq_or_eq_neg o₁ with rfl | rfl <;>
      rcases (finBasisOfFinrankEq K Q₂ hn).orientation_eq_or_eq_neg o₂ with rfl | rfl <;>
      simp only [prod_neg_left, prod_neg_right, lineExtension_neg, Orientation.map_neg,
        Orientation.reindex_neg, Module.Ray.units_smul_neg, key]
  intro e₁ e₂
  choose s hs using fun i ↦ hπ₁ (e₁ i)
  choose t ht using fun i ↦ hπ₂ (e₂ i)
  obtain ⟨BA, hBA⟩ := Basis.exists_coe_eq_cons_lift ha hker₁ e₁ s hs
  obtain ⟨BB, hBB⟩ := Basis.exists_coe_eq_cons_lift hb hker₂ e₂ t ht
  set w : Fin (m + n) → P := Fin.append (fun i ↦ g (s i, 0)) (fun j ↦ g (0, t j))
  have hxy (c d : K) : g (c • a, d • b) = c • g (a, 0) + d • g (0, b) := by
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  obtain ⟨C, hC, hCo⟩ := exists_basis_orientation_eq_smul_map_prod g BA BB hBA hBB hA hB
  -- The iterated extension has the orientation of a basis `γ x + δ y, α x + β y, s, t`.
  obtain ⟨E, hE⟩ := Basis.exists_coe_eq_cons_lift hν hp ((e₁.prod e₂).reindex finSumFinEquiv)
    (q ∘ w) fun i ↦ by
      induction i using Fin.addCases <;> simp [w, hpq, hs, ht]
  obtain ⟨D, hD⟩ := Basis.exists_coe_eq_cons_lift hc hq E (Fin.cons (g (α • a, β • b)) w)
    fun i ↦ by
      rw [hE]
      induction i using Fin.cases <;> simp
  rw [prod_basis_orientation, lineExtension_basis_orientation hν hp hps hmn _ E (by simp [hE])
      (fun i ↦ by
        induction i using Fin.addCases <;> simp [hE, w, hpq, hs, ht]),
    lineExtension_basis_orientation hc hq hqs hQ E D (by simp [hD]) (fun i ↦ by
      rw [hD, hE]
      induction i using Fin.cases <;> simp),
    lineExtension_basis_orientation ha hker₁ hπ₁ hm e₁ BA (by simp [hBA]) (by simp [hBA, hs]),
    lineExtension_basis_orientation hb hker₂ hπ₂ hn e₂ BB (by simp [hBB]) (by simp [hBB, ht]),
    ← hCo, (C.orientation_eq_iff_of_cons_cons D hC
      (by rw [hD, hxy, hxy, add_comm (γ • _), add_comm (α • _)])).2 (by linarith)]

/-- **The boundary orientation at a breaking.** In the situation of
`Orientation.lineExtension_lineExtension_prod`, orient the quotient `Q` of `P` by the translation
`g (γ a, δ b)` through `[g (γ a, δ b)][Q] = [P]`, with `P` oriented as the image of `[A][B]`.
Let `H` be a hyperplane of `Q` which `p` maps isomorphically onto `Q₁ × Q₂`, the tangent space of
the broken stratum, and let `ν = q (g (α a, β b))`, with `β γ < α δ`, be the outward vector. Then
the outward-first orientation of `H` is `(-1) ^ dim A` times the product orientation `[Q₁][Q₂]`. -/
theorem transverse_eq_smul_map_prod_of_lineExtension_eq
    (ha : a ≠ 0) (hker₁ : LinearMap.ker π₁ = K ∙ a) (hπ₁ : Function.Surjective π₁)
    (hb : b ≠ 0) (hker₂ : LinearMap.ker π₂ = K ∙ b) (hπ₂ : Function.Surjective π₂)
    (g : (A × B) ≃ₗ[K] P) {q : P →ₗ[K] Q} {p : Q →ₗ[K] Q₁ × Q₂}
    (hpq : ∀ x, p (q (g x)) = (π₁ x.1, π₂ x.2)) (hc : g (γ • a, δ • b) ≠ 0)
    (hq : LinearMap.ker q = K ∙ g (γ • a, δ • b)) (hqs : Function.Surjective q)
    (h : β * γ < α * δ) {H : Submodule K Q} (hν : q (g (α • a, β • b)) ∉ H)
    (e : H ≃ₗ[K] Q₁ × Q₂) (he : ∀ x : H, e x = p x)
    (o₁ : Orientation K Q₁ (Fin m)) (o₂ : Orientation K Q₂ (Fin n))
    (o : Orientation K Q (Fin (m + n + 1)))
    (hm : finrank K Q₁ = m) (hn : finrank K Q₂ = n)
    (hA : finrank K A = m + 1) (hB : finrank K B = n + 1) (hQ : finrank K Q = m + n + 1)
    (hH : finrank K H = m + n)
    (ho : lineExtension hc hq hqs o hQ = reindex K P (finCongr (by omega))
      (map (Fin (m + 1 + (n + 1))) g (prod (lineExtension ha hker₁ hπ₁ o₁ hm)
        (lineExtension hb hker₂ hπ₂ o₂ hn) hA hB))) :
    o.transverse hQ hH hν = (-1 : Kˣ) ^ (m + 1) • map (Fin (m + n)) e.symm (prod o₁ o₂ hm hn) := by
  have hν₀ : q (g (α • a, β • b)) ≠ 0 := fun h₀ ↦ hν (h₀ ▸ H.zero_mem)
  have hps : Function.Surjective p := fun y ↦ ⟨e.symm y, by rw [← he, e.apply_symm_apply]⟩
  have hmn : finrank K (Q₁ × Q₂) = m + n := by rw [Module.finrank_prod, hm, hn]
  have ha₀ : π₁ a = 0 := LinearMap.mem_ker.1 (hker₁ ▸ Submodule.mem_span_singleton_self a)
  have hb₀ : π₂ b = 0 := LinearMap.mem_ker.1 (hker₂ ▸ Submodule.mem_span_singleton_self b)
  have hp : LinearMap.ker p = K ∙ q (g (α • a, β • b)) :=
    LinearMap.ker_eq_span_singleton_of_finrank_eq_add_one hps (by rw [hQ, hmn])
      (by simp [hpq, ha₀, hb₀]) hν₀
  -- The orientation of `Q` is `(-1) ^ (m + 1)` times `[ν][Q₁][Q₂]`.
  have key := lineExtension_lineExtension_prod ha hker₁ hπ₁ hb hker₂ hπ₂ g hpq hc hq hqs hν₀ hp hps
    h o₁ o₂ hm hn hA hB hQ
  rw [← ho, ← lineExtension_units_smul, lineExtension_inj] at key
  rw [← transverse_lineExtension hν₀ hp hps hmn hν e he hQ hH, key, transverse_units_smul,
    smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]

end Broken

end Orientation
