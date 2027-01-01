/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.LocallySymmetric.Basic

/-!
# Hecke translations of arithmetic locally symmetric spaces

Let `X_U = G(K)\(E × G(𝔸_{K,f})/U)` be the locally symmetric space of an affine group `G` over `K`
at the level `U`, with archimedean factor `E`. Let `g ∈ G(𝔸_{K,f})` and let `U'` and `U` be levels
with `g⁻¹ U' g ≤ U`. Since `a u g = a g (g⁻¹ u g)`, right multiplication by `g` on `G(𝔸_{K,f})`
induces a map

`X_{U'} → X_U`, `[x, a]_{U'} ↦ [x, a g]_U`.

It is an open quotient map, and a homeomorphism `r_g : X_{g U g⁻¹} ≃ X_U` when `U' = g U g⁻¹`. For
`g = 1` it is the level map. Translation by `g` followed by translation by `h` is translation by
`g h`, that is, `r_h ∘ r_g = r_{g h}`. So `G(𝔸_{K,f})` acts from the right on the system of all
levels.

The target level is allowed to be larger than `g⁻¹ U' g`, so that both legs of a Hecke
correspondence `X_U ← X_{U ∩ g U g⁻¹} → X_U`, `[x, a] ↦ [x, a]` and `[x, a] ↦ [x, a g]`, are maps of
this form.

If `G` is commutative, then `g⁻¹ U g = U` for every `g`, and `G(𝔸_{K,f})` acts on each `X_U`. If `U`
is open, then an open subgroup acts trivially. If also `E` is a point, then the kernel of the action
is `G(K) U`, and it contains the closure of `G(K)`.

If `U` normalizes `U' ≤ U`, then the fibres of `X_{U'} → X_U` are the orbits of `U` acting on
`X_{U'}` by right translations.

## Main definitions

* `TauCeti.AdelicPoints.LocallySymmetricSpace.rightTranslation`: the map `[x, a]_{U'} ↦ [x, a g]_U`.
* `TauCeti.AdelicPoints.LocallySymmetricSpace.translate`: the homeomorphism
  `r_g : X_{U'} ≃ₜ X_U` for `U' = g U g⁻¹`.
* `TauCeti.AdelicPoints.LocallySymmetricSpace.translationHom E U`: the action of `G(𝔸_{K,f})` on
  `X_U` for commutative `G`.

## Main results

* `TauCeti.AdelicPoints.LocallySymmetricSpace.rightTranslation_rightTranslation`,
  `TauCeti.AdelicPoints.LocallySymmetricSpace.translate_trans`: composition.
* `TauCeti.AdelicPoints.LocallySymmetricSpace.levelMap_rightTranslation`,
  `TauCeti.AdelicPoints.LocallySymmetricSpace.rightTranslation_levelMap`,
  `TauCeti.AdelicPoints.LocallySymmetricSpace.translate_levelMap`: translations commute with level
  maps.
* `TauCeti.AdelicPoints.LocallySymmetricSpace.levelMap_eq_levelMap_iff`: the fibres of
  `X_{U'} → X_U` when `U` normalizes `U'`.
* `TauCeti.AdelicPoints.LocallySymmetricSpace.ker_translationHom`: for commutative `G` and a point
  `E`, the kernel of the action on `X_U` is `G(K) U`.

## References

* P. B. Allen, F. Calegari, A. Caraiani, T. Gee, D. Helm, B. V. Le Hung, J. Newton, P. Scholze,
  R. Taylor, J. A. Thorne, *Potential automorphy over CM fields*, Ann. of Math. 197 (2023),
  §2.1.1, pp. 909–910.
* J. Newton, J. A. Thorne, *Torsion Galois representations over CM fields and Hecke algebras in the
  derived category*, Forum Math. Sigma 4 (2016), e21, §3.1, pp. 40–41.
-/

public section

open IsDedekindDomain

namespace TauCeti.AdelicPoints.LocallySymmetricSpace

noncomputable section

variable {R K H : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [Semiring H] [HopfAlgebra K H]
  {E : Type*} [MulAction (WithConv (H →ₐ[K] K)) E]
  {U U' U'' V V' : Subgroup (FiniteAdelicPoints R K H)} {g h : FiniteAdelicPoints R K H}

/-- **Right translation** by `g ∈ G(𝔸_{K,f})`, for levels with `g⁻¹ U' g ≤ U`: the map
`X_{U'} → X_U`, `[x, a]_{U'} ↦ [x, a g]_U`. -/
def rightTranslation (g : FiniteAdelicPoints R K H) (hg : ∀ u ∈ U', g⁻¹ * u * g ∈ U) :
    LocallySymmetricSpace E U' → LocallySymmetricSpace E U :=
  lift (fun x a ↦ mk U x (a * g)) fun γ x a u hu ↦ by
    rw [← mk_smul_smul γ x (a * g), ← mk_mul_of_mem _ (γ • (a * g)) (hg u hu)]
    simp only [rational_smul_def, mul_assoc, mul_inv_cancel_left]

/-- Right translation by `g` sends `[x, a]_{U'}` to `[x, a g]_U`. -/
@[simp]
theorem rightTranslation_mk (hg : ∀ u ∈ U', g⁻¹ * u * g ∈ U) (x : E)
    (a : FiniteAdelicPoints R K H) : rightTranslation g hg (mk U' x a) = mk U x (a * g) :=
  lift_mk _ _ x a

/-! ### The action laws -/

/-- Right translation by `1` is the level map. -/
@[simp]
theorem rightTranslation_one (h₁ : ∀ u ∈ U', 1⁻¹ * u * 1 ∈ U) :
    rightTranslation (E := E) 1 h₁ = levelMap fun u hu ↦ by simpa using h₁ u hu := by
  ext x a
  simp

/-- Right translation by `g` followed by right translation by `h` is right translation by `g h`. -/
@[simp]
theorem rightTranslation_rightTranslation (hg : ∀ u ∈ U'', g⁻¹ * u * g ∈ U')
    (hh : ∀ u ∈ U', h⁻¹ * u * h ∈ U) (s : LocallySymmetricSpace E U'') :
    rightTranslation h hh (rightTranslation g hg s) =
      rightTranslation (g * h) (fun u hu ↦ by simpa [mul_assoc] using hh _ (hg u hu)) s := by
  cases s
  simp [mul_assoc]

/-- Right translation followed by a level map is right translation to the larger level. -/
@[simp]
theorem levelMap_rightTranslation (hg : ∀ u ∈ U'', g⁻¹ * u * g ∈ U') (hU : U' ≤ U)
    (s : LocallySymmetricSpace E U'') :
    levelMap hU (rightTranslation g hg s) = rightTranslation g (fun u hu ↦ hU (hg u hu)) s := by
  cases s
  simp

/-- A level map followed by right translation is right translation from the smaller level. -/
@[simp]
theorem rightTranslation_levelMap (hU : U'' ≤ U') (hg : ∀ u ∈ U', g⁻¹ * u * g ∈ U)
    (s : LocallySymmetricSpace E U'') :
    rightTranslation g hg (levelMap hU s) = rightTranslation g (fun u hu ↦ hg u (hU hu)) s := by
  cases s
  simp

/-- Right translation by an element `g` of the target level is the level map. -/
theorem rightTranslation_of_mem (hg : g ∈ U) (hU : U' ≤ U) :
    rightTranslation (E := E) g (fun _ hu ↦ mul_mem (mul_mem (inv_mem hg) (hU hu)) hg) =
      levelMap hU := by
  ext x a
  rw [rightTranslation_mk, levelMap_mk, mk_mul_of_mem x a hg]

/-! ### The fibres of the level maps -/

/-- **The fibres of a normal change of level.** If `U` normalizes `U' ≤ U`, then two points of
`X_{U'}` have the same image in `X_U` exactly when one is the right translate of the other by an
element of `U`. -/
theorem levelMap_eq_levelMap_iff (hU : U' ≤ U) (hn : ∀ u ∈ U, ∀ u' ∈ U', u⁻¹ * u' * u ∈ U')
    {s t : LocallySymmetricSpace E U'} :
    levelMap hU t = levelMap hU s ↔ ∃ u, ∃ hu : u ∈ U, rightTranslation u (hn u hu) s = t := by
  cases s
  simp [levelMap_eq_mk_iff]

/-! ### Translations for a commutative group -/

section Commutative

variable [Coalgebra.IsCocomm K H]

variable (E U) in
/-- **Translation for a commutative group.** If `G` is commutative, then `G(𝔸_{K,f})` acts on `X_U`
for every `U`, the element `g` acting by `[x, a]_U ↦ [x, a g]_U`. -/
def translationHom : FiniteAdelicPoints R K H →* Equiv.Perm (LocallySymmetricSpace E U) where
  toFun g :=
    { toFun := rightTranslation g fun u hu ↦ by rwa [inv_mul_cancel_comm]
      invFun := rightTranslation g⁻¹ fun u hu ↦ by rwa [inv_mul_cancel_comm]
      left_inv := fun s ↦ by cases s; simp
      right_inv := fun s ↦ by cases s; simp }
  map_one' := by ext s; cases s; simp
  map_mul' g g' := by ext s; cases s; simp [mul_assoc, mul_comm g]

/-- The translation by `g` sends `[x, a]_U` to `[x, a g]_U`. -/
@[simp]
theorem translationHom_mk (g : FiniteAdelicPoints R K H) (x : E) (a : FiniteAdelicPoints R K H) :
    translationHom E U g (mk U x a) = mk U x (a * g) :=
  rightTranslation_mk (fun u hu ↦ by rwa [inv_mul_cancel_comm]) x a

/-- The inverse of the translation by `g` sends `[x, a]_U` to `[x, a g⁻¹]_U`. -/
@[simp]
theorem translationHom_symm_mk (g : FiniteAdelicPoints R K H) (x : E)
    (a : FiniteAdelicPoints R K H) :
    (translationHom E U g).symm (mk U x a) = mk U x (a * g⁻¹) := by
  simp [Equiv.symm_apply_eq]

variable (E U) in
/-- The level `U` acts trivially on `X_U`. -/
theorem le_ker_translationHom : U ≤ (translationHom E U).ker := by
  intro u hu
  rw [MonoidHom.mem_ker]
  ext s
  cases s
  simp [hu]

variable (E U) in
/-- When `E` has at most one point, the rational points act trivially on `X_U`. -/
theorem range_finiteDiagonal_le_ker_translationHom [Subsingleton E] :
    (finiteDiagonal R K H).range ≤ (translationHom E U).ker := by
  rintro _ ⟨γ, rfl⟩
  rw [MonoidHom.mem_ker]
  ext s
  cases s with | _ x a
  rw [translationHom_mk, mul_comm, ← rational_smul_def, Equiv.Perm.one_apply, ← mk_smul_smul γ x a,
    Subsingleton.elim (γ • x) x]

variable (E U) in
/-- When `E` is a point, the elements of `G(𝔸_{K,f})` that act trivially on `X_U` are those of
`G(K) U`. -/
theorem ker_translationHom [Nonempty E] [Subsingleton E] :
    (translationHom E U).ker = (finiteDiagonal R K H).range ⊔ U := by
  refine le_antisymm (fun g hg ↦ ?_)
    (sup_le (range_finiteDiagonal_le_ker_translationHom E U) (le_ker_translationHom E U))
  have h := DFunLike.congr_fun hg (mk U (Classical.arbitrary E) 1)
  rw [translationHom_mk, one_mul, Equiv.Perm.one_apply, eq_comm, mk_eq_mk_iff] at h
  obtain ⟨γ, u, hu, -, rfl⟩ := h
  rw [rational_smul_def, mul_one]
  exact Subgroup.mul_mem_sup ⟨γ, rfl⟩ hu

variable (E) in
/-- If `U` is open, then an open subgroup of `G(𝔸_{K,f})` acts trivially on `X_U`. -/
theorem isOpen_ker_translationHom (hU : IsOpen (U : Set (FiniteAdelicPoints R K H))) :
    IsOpen ((translationHom E U).ker : Set (FiniteAdelicPoints R K H)) :=
  Subgroup.isOpen_mono (le_ker_translationHom E U) hU

variable (E) in
/-- If `U` is open and `E` has at most one point, then not only `G(K)` but also its closure in
`G(𝔸_{K,f})` acts trivially on `X_U`. -/
theorem topologicalClosure_range_finiteDiagonal_le_ker_translationHom [Subsingleton E]
    (hU : IsOpen (U : Set (FiniteAdelicPoints R K H))) :
    (finiteDiagonal R K H).range.topologicalClosure ≤ (translationHom E U).ker :=
  Subgroup.topologicalClosure_minimal _ (range_finiteDiagonal_le_ker_translationHom E U)
    (Subgroup.isClosed_of_isOpen _ (isOpen_ker_translationHom E hU))

end Commutative

/-! ### Translations as homeomorphisms -/

variable [TopologicalSpace E]

/-- Right translations are continuous. -/
@[fun_prop]
theorem continuous_rightTranslation (hg : ∀ u ∈ U', g⁻¹ * u * g ∈ U) :
    Continuous (rightTranslation (E := E) g hg) :=
  continuous_iff.2 <| by
    simpa only [rightTranslation_mk] using
      continuous_mk continuous_fst (continuous_snd.mul_const g)

/-- **The Hecke translation** `r_g : X_{U'} ≃ X_U`, `[x, a]_{U'} ↦ [x, a g]_U`, for
`U' = g U g⁻¹` (given on elements, so that no particular form of the conjugate level is fixed). It
is a homeomorphism, with inverse right translation by `g⁻¹`. -/
def translate (g : FiniteAdelicPoints R K H) (hg : ∀ u, u ∈ U' ↔ g⁻¹ * u * g ∈ U) :
    LocallySymmetricSpace E U' ≃ₜ LocallySymmetricSpace E U where
  toFun := rightTranslation g fun u ↦ (hg u).1
  invFun := rightTranslation g⁻¹ fun u hu ↦ (hg _).2 <| by simpa [mul_assoc] using hu
  left_inv s := by cases s; simp
  right_inv s := by cases s; simp
  continuous_toFun := continuous_rightTranslation _
  continuous_invFun := continuous_rightTranslation _

/-- The Hecke translation by `g` is right translation by `g`. -/
@[simp]
theorem coe_translate (hg : ∀ u, u ∈ U' ↔ g⁻¹ * u * g ∈ U) :
    ⇑(translate (E := E) g hg) = rightTranslation g fun u ↦ (hg u).1 :=
  (rfl)

/-- The inverse of the Hecke translation by `g` is the Hecke translation by `g⁻¹`. -/
@[simp]
theorem translate_symm (hg : ∀ u, u ∈ U' ↔ g⁻¹ * u * g ∈ U) :
    (translate (E := E) g hg).symm = translate g⁻¹ fun u ↦ by
      rw [hg]; simp [mul_assoc] :=
  Homeomorph.ext fun s ↦ (Homeomorph.symm_apply_eq _).2 <| by cases s; simp

/-- The Hecke translation by `1` is the identity. -/
@[simp]
theorem translate_one (h₁ : ∀ u, u ∈ U ↔ 1⁻¹ * u * 1 ∈ U) :
    translate (E := E) 1 h₁ = Homeomorph.refl _ :=
  Homeomorph.ext fun s ↦ by cases s; simp

/-- **Hecke translations compose**: translating by `g` and then by `h` is translating by `g h`, that
is, `r_h ∘ r_g = r_{g h}`. -/
@[simp]
theorem translate_trans (hg : ∀ u, u ∈ U'' ↔ g⁻¹ * u * g ∈ U')
    (hh : ∀ u, u ∈ U' ↔ h⁻¹ * u * h ∈ U) :
    (translate (E := E) g hg).trans (translate h hh) =
      translate (g * h) fun u ↦ (hg u).trans <| (hh _).trans <| by
        simp only [mul_inv_rev, mul_assoc] :=
  Homeomorph.ext fun s ↦ by cases s; simp [mul_assoc]

/-- **Hecke translations commute with level maps**: `r_g ∘ π = π ∘ r_g`. -/
theorem translate_levelMap (hV : V' ≤ V) (hU : U' ≤ U) (hg : ∀ u, u ∈ V ↔ g⁻¹ * u * g ∈ U)
    (hg' : ∀ u, u ∈ V' ↔ g⁻¹ * u * g ∈ U') (s : LocallySymmetricSpace E V') :
    translate g hg (levelMap hV s) = levelMap hU (translate g hg' s) := by
  simp

/-- Right translations are open quotient maps; in particular they are surjective. -/
theorem isOpenQuotientMap_rightTranslation (hg : ∀ u ∈ U', g⁻¹ * u * g ∈ U) :
    IsOpenQuotientMap (rightTranslation (E := E) g hg) := by
  -- Translate to the level `g⁻¹ U' g`, then apply a level map.
  let W := U'.map (MulAut.conj g⁻¹ : FiniteAdelicPoints R K H →* FiniteAdelicPoints R K H)
  have hW (u : FiniteAdelicPoints R K H) : u ∈ U' ↔ g⁻¹ * u * g ∈ W := by
    simp [W, Subgroup.map_equiv_eq_comap_symm, mul_assoc]
  have hWU : W ≤ U := by
    rintro _ ⟨u, hu, rfl⟩
    simpa using hg u hu
  have h : rightTranslation (E := E) g hg = levelMap hWU ∘ translate g hW := by
    ext x a
    simp
  rw [h]
  exact (isOpenQuotientMap_levelMap hWU).comp (translate g hW).isOpenQuotientMap

end

end TauCeti.AdelicPoints.LocallySymmetricSpace
