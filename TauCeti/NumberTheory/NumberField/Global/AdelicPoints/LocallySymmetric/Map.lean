/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.LocallySymmetric.Translation

/-!
# Functoriality of arithmetic locally symmetric spaces

Let `G = Spec H` and `G' = Spec H'` be affine groups over `K`, let `φ : H' → H` be the coordinate
map of a homomorphism `G → G'`, and let `f : E → E'` be a map from a `G(K)`-space to a
`G'(K)`-space that is equivariant along `G(K) → G'(K)`. If `G(𝔸_{K,f}) → G'(𝔸_{K,f})` maps the level
`U` into the level `U'`, there is an induced map

`G(K)\(E × G(𝔸_{K,f})/U) → G'(K)\(E' × G'(𝔸_{K,f})/U')`, `[x, a]_U ↦ [f x, φ a]_{U'}`.

It is compatible with composition, with level maps and with right translations. For `φ` the identity
this is functoriality in the archimedean factor, and an equivariant homeomorphism `E ≃ E'` induces a
homeomorphism of locally symmetric spaces. So the space depends only on the isomorphism class of the
archimedean factor: it can be computed in any model of the symmetric space.

## Main definitions

* `TauCeti.AdelicPoints.LocallySymmetricSpace.map`: the map `[x, a]_U ↦ [f x, φ a]_{U'}`.
* `TauCeti.AdelicPoints.LocallySymmetricSpace.congr`: the homeomorphism induced by an equivariant
  homeomorphism of archimedean factors.

## Main results

* `TauCeti.AdelicPoints.LocallySymmetricSpace.map_map`: composition.
* `TauCeti.AdelicPoints.LocallySymmetricSpace.levelMap_map`,
  `TauCeti.AdelicPoints.LocallySymmetricSpace.map_levelMap`,
  `TauCeti.AdelicPoints.LocallySymmetricSpace.map_rightTranslation`: compatibility with level maps
  and right translations.
* `TauCeti.AdelicPoints.LocallySymmetricSpace.continuous_map`,
  `TauCeti.AdelicPoints.LocallySymmetricSpace.isOpenQuotientMap_map`: topological properties.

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

variable {R K H H' H'' : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [Semiring H] [HopfAlgebra K H] [Semiring H'] [HopfAlgebra K H']
  [Semiring H''] [HopfAlgebra K H'']
  {E E' E'' : Type*} [MulAction (WithConv (H →ₐ[K] K)) E] [MulAction (WithConv (H' →ₐ[K] K)) E']
  [MulAction (WithConv (H'' →ₐ[K] K)) E'']
  {U V : Subgroup (FiniteAdelicPoints R K H)} {U' V' : Subgroup (FiniteAdelicPoints R K H')}
  {U'' : Subgroup (FiniteAdelicPoints R K H'')}

/-- **Functoriality of locally symmetric spaces.** Let `φ : H' → H` be the coordinate map of a
homomorphism `G → G'`, let `f : E → E'` be equivariant along `G(K) → G'(K)`, and suppose that
`G(𝔸_{K,f}) → G'(𝔸_{K,f})` maps `U` into `U'`. This is the induced map
`G(K)\(E × G(𝔸_{K,f})/U) → G'(K)\(E' × G'(𝔸_{K,f})/U')`, `[x, a]_U ↦ [f x, φ a]_{U'}`. -/
def map (φ : H' →ₐc[K] H) (f : E → E')
    (hf : ∀ (γ : WithConv (H →ₐ[K] K)) x, f (γ • x) = BialgHom.mapDomain φ γ • f x)
    (hU : ∀ u ∈ U, BialgHom.mapDomain φ u ∈ U') :
    LocallySymmetricSpace E U → LocallySymmetricSpace E' U' :=
  lift (fun x a ↦ mk U' (f x) (BialgHom.mapDomain φ a)) fun γ x a u hu ↦ by
    rw [map_mul, mk_mul_of_mem _ _ (hU u hu), hf, rational_smul_def, map_mul,
      mapDomain_finiteDiagonal, ← rational_smul_def, mk_smul_smul]

/-- The induced map sends `[x, a]_U` to `[f x, φ a]_{U'}`. -/
@[simp]
theorem map_mk (φ : H' →ₐc[K] H) (f : E → E')
    (hf : ∀ (γ : WithConv (H →ₐ[K] K)) x, f (γ • x) = BialgHom.mapDomain φ γ • f x)
    (hU : ∀ u ∈ U, BialgHom.mapDomain φ u ∈ U') (x : E) (a : FiniteAdelicPoints R K H) :
    map φ f hf hU (mk U x a) = mk U' (f x) (BialgHom.mapDomain φ a) :=
  lift_mk _ _ x a

/-- The identity induces the level map. -/
@[simp]
theorem map_id (hf : ∀ (γ : WithConv (H →ₐ[K] K)) (x : E),
    id (γ • x) = BialgHom.mapDomain (.id K H) γ • id x)
    (hU : ∀ u ∈ U, BialgHom.mapDomain (.id K H) u ∈ V) :
    map (.id K H) (id : E → E) hf hU =
      levelMap fun u hu ↦ by
        simpa only [BialgHom.mapDomain_id, MonoidHom.id_apply] using hU u hu := by
  ext x a
  rw [map_mk, levelMap_mk, BialgHom.mapDomain_id, MonoidHom.id_apply, id]

/-- The map induced by `(φ, f)` followed by the map induced by `(ψ, g)` is the map induced by the
composites. -/
@[simp]
theorem map_map (φ : H' →ₐc[K] H) (ψ : H'' →ₐc[K] H') (f : E → E') (g : E' → E'')
    (hf : ∀ (γ : WithConv (H →ₐ[K] K)) x, f (γ • x) = BialgHom.mapDomain φ γ • f x)
    (hg : ∀ (γ : WithConv (H' →ₐ[K] K)) x, g (γ • x) = BialgHom.mapDomain ψ γ • g x)
    (hU : ∀ u ∈ U, BialgHom.mapDomain φ u ∈ U') (hU' : ∀ u ∈ U', BialgHom.mapDomain ψ u ∈ U'')
    (s : LocallySymmetricSpace E U) :
    map ψ g hg hU' (map φ f hf hU s) =
      map (φ.comp ψ) (g ∘ f)
        (fun γ x ↦ by
          rw [Function.comp_apply, hf, hg, BialgHom.mapDomain_comp, MonoidHom.comp_apply,
            Function.comp_apply])
        (fun u hu ↦ by
          rw [BialgHom.mapDomain_comp, MonoidHom.comp_apply]
          exact hU' _ (hU u hu)) s := by
  cases s
  rw [map_mk, map_mk, map_mk, BialgHom.mapDomain_comp, MonoidHom.comp_apply, Function.comp_apply]

/-- An induced map followed by a level map is the induced map to the larger level. -/
@[simp]
theorem levelMap_map (φ : H' →ₐc[K] H) (f : E → E')
    (hf : ∀ (γ : WithConv (H →ₐ[K] K)) x, f (γ • x) = BialgHom.mapDomain φ γ • f x)
    (hU : ∀ u ∈ U, BialgHom.mapDomain φ u ∈ U') (h : U' ≤ V') (s : LocallySymmetricSpace E U) :
    levelMap h (map φ f hf hU s) = map φ f hf (fun u hu ↦ h (hU u hu)) s := by
  cases s
  rw [map_mk, map_mk, levelMap_mk]

/-- A level map followed by an induced map is the induced map from the smaller level. -/
@[simp]
theorem map_levelMap (φ : H' →ₐc[K] H) (f : E → E')
    (hf : ∀ (γ : WithConv (H →ₐ[K] K)) x, f (γ • x) = BialgHom.mapDomain φ γ • f x) (h : V ≤ U)
    (hU : ∀ u ∈ U, BialgHom.mapDomain φ u ∈ U') (s : LocallySymmetricSpace E V) :
    map φ f hf hU (levelMap h s) = map φ f hf (fun u hu ↦ hU u (h hu)) s := by
  cases s
  rw [map_mk, levelMap_mk, map_mk]

/-- Right translation by `g` followed by the map induced by `φ` and `f` is the induced map followed
by right translation by `φ g`. -/
theorem map_rightTranslation (φ : H' →ₐc[K] H) (f : E → E')
    (hf : ∀ (γ : WithConv (H →ₐ[K] K)) x, f (γ • x) = BialgHom.mapDomain φ γ • f x)
    {g : FiniteAdelicPoints R K H} (hg : ∀ u ∈ U, g⁻¹ * u * g ∈ V)
    (hU : ∀ u ∈ U, BialgHom.mapDomain φ u ∈ U')
    (hV : ∀ u ∈ V, BialgHom.mapDomain φ u ∈ V')
    (hg' : ∀ u ∈ U', (BialgHom.mapDomain φ g)⁻¹ * u * BialgHom.mapDomain φ g ∈ V')
    (s : LocallySymmetricSpace E U) :
    map φ f hf hV (rightTranslation g hg s) =
      rightTranslation (BialgHom.mapDomain φ g) hg' (map φ f hf hU s) := by
  cases s
  rw [rightTranslation_mk, map_mk, map_mk, rightTranslation_mk, map_mul]

/-! ### Topology -/

section Topology

variable [TopologicalSpace E] [TopologicalSpace E']

/-- The map induced by a continuous equivariant map is continuous. -/
@[fun_prop]
theorem continuous_map (φ : H' →ₐc[K] H) {f : E → E'}
    (hf : ∀ (γ : WithConv (H →ₐ[K] K)) x, f (γ • x) = BialgHom.mapDomain φ γ • f x)
    (hU : ∀ u ∈ U, BialgHom.mapDomain φ u ∈ U') (hfc : Continuous f) :
    Continuous (map φ f hf hU) :=
  continuous_iff.2 <| by
    simpa only [map_mk, Function.comp_def] using continuous_mk (hfc.comp continuous_fst)
      (φ.continuous_mapDomain.comp continuous_snd)

/-- If `G'(K)` acts on `E'` by homeomorphisms, the induced map is an open quotient map when
`E → E'` and `G(𝔸_{K,f}) → G'(𝔸_{K,f})` are. -/
theorem isOpenQuotientMap_map [ContinuousConstSMul (WithConv (H' →ₐ[K] K)) E']
    (φ : H' →ₐc[K] H) {f : E → E'}
    (hf : ∀ (γ : WithConv (H →ₐ[K] K)) x, f (γ • x) = BialgHom.mapDomain φ γ • f x)
    (hU : ∀ u ∈ U, BialgHom.mapDomain φ u ∈ U') (hfo : IsOpenQuotientMap f)
    (hφ : IsOpenQuotientMap (BialgHom.mapDomain (A := FiniteAdeleRing R K) φ)) :
    IsOpenQuotientMap (map φ f hf hU) := by
  have h : IsOpenQuotientMap (map φ f hf hU ∘ fun p : E × FiniteAdelicPoints R K H ↦
      mk U p.1 p.2) := by
    simpa only [Function.comp_def, map_mk, Prod.map] using
      (isOpenQuotientMap_mk E' U').comp (hfo.prodMap hφ)
  exact .of_comp (isQuotientMap_mk E U).continuous (isQuotientMap_mk E U).surjective
    (continuous_map φ hf hU hfo.continuous) h

end Topology

/-! ### Change of archimedean factor -/

section Congr

variable {F F' : Type*} [MulAction (WithConv (H →ₐ[K] K)) F] [MulAction (WithConv (H →ₐ[K] K)) F']
  [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace F']

variable (U) in
/-- **Change of archimedean factor.** A `G(K)`-equivariant homeomorphism `E ≃ F` induces a
homeomorphism `G(K)\(E × G(𝔸_{K,f})/U) ≃ G(K)\(F × G(𝔸_{K,f})/U)`, `[x, a]_U ↦ [e x, a]_U`. -/
def congr (e : E ≃ₜ F) (he : ∀ (γ : WithConv (H →ₐ[K] K)) x, e (γ • x) = γ • e x) :
    LocallySymmetricSpace E U ≃ₜ LocallySymmetricSpace F U where
  toFun := map (.id K H) e (fun γ x ↦ by rw [BialgHom.mapDomain_id, MonoidHom.id_apply, he])
    fun u hu ↦ by rwa [BialgHom.mapDomain_id, MonoidHom.id_apply]
  invFun := map (.id K H) e.symm
    (fun γ y ↦ by rw [BialgHom.mapDomain_id, MonoidHom.id_apply, e.symm_apply_eq, he,
      e.apply_symm_apply])
    fun u hu ↦ by rwa [BialgHom.mapDomain_id, MonoidHom.id_apply]
  left_inv s := by
    cases s
    rw [map_mk, map_mk, BialgHom.mapDomain_id, MonoidHom.id_apply, MonoidHom.id_apply,
      e.symm_apply_apply]
  right_inv s := by
    cases s
    rw [map_mk, map_mk, BialgHom.mapDomain_id, MonoidHom.id_apply, MonoidHom.id_apply,
      e.apply_symm_apply]
  continuous_toFun := continuous_map _ _ _ e.continuous
  continuous_invFun := continuous_map _ _ _ e.symm.continuous

/-- The homeomorphism induced by `e` is the map induced by the identity of `G` and `e`. -/
theorem coe_congr (e : E ≃ₜ F) (he : ∀ (γ : WithConv (H →ₐ[K] K)) x, e (γ • x) = γ • e x) :
    ⇑(congr U e he) = map (.id K H) e
      (fun γ x ↦ by rw [BialgHom.mapDomain_id, MonoidHom.id_apply, he])
      (fun u hu ↦ by rwa [BialgHom.mapDomain_id, MonoidHom.id_apply]) :=
  (rfl)

/-- The homeomorphism induced by `e` sends `[x, a]_U` to `[e x, a]_U`. -/
@[simp]
theorem congr_mk (e : E ≃ₜ F) (he : ∀ (γ : WithConv (H →ₐ[K] K)) x, e (γ • x) = γ • e x) (x : E)
    (a : FiniteAdelicPoints R K H) : congr U e he (mk U x a) = mk U (e x) a := by
  rw [coe_congr, map_mk, BialgHom.mapDomain_id, MonoidHom.id_apply]

/-- The inverse of the homeomorphism induced by `e` is the one induced by the inverse of `e`. -/
@[simp]
theorem congr_symm (e : E ≃ₜ F) (he : ∀ (γ : WithConv (H →ₐ[K] K)) x, e (γ • x) = γ • e x) :
    (congr U e he).symm =
      congr U e.symm fun γ y ↦ by rw [e.symm_apply_eq, he, e.apply_symm_apply] :=
  Homeomorph.ext fun s ↦ (Homeomorph.symm_apply_eq _).2 <| by cases s; simp

/-- The identity induces the identity. -/
@[simp]
theorem congr_refl
    (he : ∀ (γ : WithConv (H →ₐ[K] K)) x, Homeomorph.refl E (γ • x) = γ • Homeomorph.refl E x) :
    congr U (Homeomorph.refl E) he = Homeomorph.refl _ :=
  Homeomorph.ext fun s ↦ by cases s; simp

/-- The homeomorphism induced by a composite is the composite of the induced homeomorphisms. -/
@[simp]
theorem congr_trans (e : E ≃ₜ F) (he : ∀ (γ : WithConv (H →ₐ[K] K)) x, e (γ • x) = γ • e x)
    (e' : F ≃ₜ F') (he' : ∀ (γ : WithConv (H →ₐ[K] K)) x, e' (γ • x) = γ • e' x) :
    (congr U e he).trans (congr U e' he') =
      congr U (e.trans e') fun γ x ↦ by simp only [Homeomorph.trans_apply, he, he'] :=
  Homeomorph.ext fun s ↦ by cases s; simp

end Congr

end

end TauCeti.AdelicPoints.LocallySymmetricSpace
