/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.PathTorsor

/-!
# Functoriality of arithmetic paths and of their classes

Let `f : T ⟶ S` and `f' : T' ⟶ S` be morphisms of schemes and `φ : T ⟶ T'` a morphism over `S`,
that is `φ ≫ f' = f`. For `S = Spec k` this is a morphism of `k`-schemes. Let `a`, `b` be
geometric points of `T` over a geometric point `y` of `S`, with images `a'`, `b'` in `T'`.

The image under `φ` of an étale path from `b` to `a` (`TauCeti.FiniteEtaleScheme.mapFiberIso`)
is an étale path from `b'` to `a'`, and its image in `S` is the image of the original path under
`f`. So `φ` carries arithmetic paths to arithmetic paths
(`TauCeti.FiniteEtaleScheme.ArithmeticPath.map`), compatibly with the groupoid operations and
with the right actions of the geometric kernels through the continuous homomorphism
`N_b → N_{b'}` induced by `φ` (`TauCeti.FiniteEtaleScheme.geometricKernelMap`). These
constructions are functorial in `φ`.

An endpoint `b` of `f` over `y`, a point with a section `s_b` of `π₁(T, b) → π₁(S, y)`, has the
image endpoint `φ_* b` of `f'` (`TauCeti.FiniteEtaleScheme.Endpoint.map`), with the section
`σ ↦ φ_* (s_b σ)`. Between image endpoints, the image of arithmetic paths is equivariant for
the actions of `π₁(S, y)`, the homomorphism of geometric kernels is equivariant for the actions
by conjugation through the sections, and transport of sections commutes with `φ_*`. Hence the
map of torsors of arithmetic paths is a map of `(π₁(S, y), N_b)`-torsors along `N_b → N_{b'}`,
and the path class of nonabelian Chabauty is natural
(`TauCeti.FiniteEtaleScheme.ArithmeticPath.map_ofTorsor`): the class of the torsor of arithmetic
paths from `φ_* b` to `φ_* a` is the image of the class of the torsor of arithmetic paths from
`b` to `a` under `H¹(π₁(S, y), N_b) → H¹(π₁(S, y), N_{b'})`.

## Main definitions

* `TauCeti.FiniteEtaleScheme.geometricKernelMap`: the continuous homomorphism `N_b →ₜ* N_{b'}`
  of geometric kernels induced by `φ`.
* `TauCeti.FiniteEtaleScheme.ArithmeticPath.map`: the image of an arithmetic path under `φ`.
* `TauCeti.FiniteEtaleScheme.Endpoint.map`: the image of an endpoint under `φ`.

## Main results

* `TauCeti.FiniteEtaleScheme.ArithmeticPath.map_op_smul`: the image of arithmetic paths is
  equivariant for the geometric kernels.
* `TauCeti.FiniteEtaleScheme.ArithmeticPath.map_id`,
  `TauCeti.FiniteEtaleScheme.ArithmeticPath.map_map`: functoriality in `φ`, and
  `TauCeti.FiniteEtaleScheme.ArithmeticPath.continuous_map`: continuity.
* `TauCeti.FiniteEtaleScheme.Endpoint.map_id`, `TauCeti.FiniteEtaleScheme.Endpoint.map_map`:
  functoriality of the image of endpoints in `φ`.
* `TauCeti.FiniteEtaleScheme.Endpoint.map_ofSection_sect_apply`: the image of the endpoint of a
  section `s` of `f` carries the section of fundamental groups of the section `s ≫ φ` of `f'`.
* `TauCeti.FiniteEtaleScheme.ArithmeticPath.map_smul`: between image endpoints, the image of
  arithmetic paths is equivariant for `π₁(S, y)`.
* `TauCeti.FiniteEtaleScheme.ArithmeticPath.transport_map`: transport along the image path is the
  image of transport.
* `TauCeti.FiniteEtaleScheme.ArithmeticPath.map_ofPoint`: the cocycle of the image path is the
  image of the cocycle of the path.
* `TauCeti.FiniteEtaleScheme.ArithmeticPath.map_ofTorsor`: naturality of the class of the torsor
  of arithmetic paths.

## References

* M. Kim, *The motivic fundamental group of `P¹ ∖ {0, 1, ∞}` and the theorem of Siegel*,
  Invent. Math. **161** (2005), §1, Proposition 1 and its proof.
* M. Kim, *Fundamental groups and Diophantine geometry*, Cent. Eur. J. Math. **8** (2010),
  633–645, pp. 637–642.
* The Stacks Project, Lemma 58.14.3 (tag 0BTX).
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry MulOpposite

universe u

namespace TauCeti.FiniteEtaleScheme

variable {S T T' T'' : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  {f : T ⟶ S} {f' : T' ⟶ S} {f'' : T'' ⟶ S} {y : Spec (.of Ω) ⟶ S}

section Kernel

variable (φ : T ⟶ T') (hφ : φ ≫ f' = f) {b : Spec (.of Ω) ⟶ T} {b' : Spec (.of Ω) ⟶ T'}
  (hb : b ≫ f = y) (hb' : b' ≫ f' = y) (hφb : b ≫ φ = b')

include hφ in
/-- The image under `φ_*` of an element of `N_b` lies in `N_{b'}`. -/
theorem mapAutFiber_mem_geometricKernel (n : geometricKernel f hb) :
    mapAutFiber φ hφb n ∈ geometricKernel f' hb' := by
  rw [mem_geometricKernel_iff, mapAutFiber_mapAutFiber hφ hφb hb' hb,
    mapAutFiber_coe_geometricKernel]

include hφ in
/-- The **homomorphism of geometric kernels** `N_b →ₜ* N_{b'}` induced by a morphism `φ` over
`S`: the restriction of `φ_* : π₁(T, b) → π₁(T', b')`. -/
def geometricKernelMap : geometricKernel f hb →ₜ* geometricKernel f' hb' where
  toFun n := ⟨mapAutFiber φ hφb n, mapAutFiber_mem_geometricKernel φ hφ hb hb' hφb n⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  continuous_toFun := ((mapAutFiber φ hφb).continuous.comp continuous_subtypeVal).subtype_mk _

/-- The homomorphism of geometric kernels is the restriction of `φ_*`. -/
@[simp]
theorem coe_geometricKernelMap_apply (n : geometricKernel f hb) :
    (geometricKernelMap φ hφ hb hb' hφb n : Aut (fiber b')) = mapAutFiber φ hφb n :=
  (rfl)

/-- The identity induces the identity of geometric kernels. -/
@[simp]
theorem geometricKernelMap_id (hφ : 𝟙 T ≫ f = f) (hφb : b ≫ 𝟙 T = b) :
    geometricKernelMap (𝟙 T) hφ hb hb hφb = ContinuousMonoidHom.id _ := by
  ext n : 2
  simp

/-- The homomorphisms of geometric kernels compose, for a morphism `χ` with a proof that it is
the composite `φ ≫ ψ`. -/
theorem geometricKernelMap_geometricKernelMap {ψ : T' ⟶ T''} (hψ : ψ ≫ f'' = f')
    {χ : T ⟶ T''} (hχ : χ ≫ f'' = f) (hφψ : φ ≫ ψ = χ) {b'' : Spec (.of Ω) ⟶ T''}
    (hb'' : b'' ≫ f'' = y) (hψb : b' ≫ ψ = b'') (hχb : b ≫ χ = b'')
    (n : geometricKernel f hb) :
    geometricKernelMap ψ hψ hb' hb'' hψb (geometricKernelMap φ hφ hb hb' hφb n) =
      geometricKernelMap χ hχ hb hb'' hχb n :=
  Subtype.ext (mapAutFiber_mapAutFiber hφψ hφb hψb hχb n)

end Kernel

namespace ArithmeticPath

section Map

variable (φ : T ⟶ T') (hφ : φ ≫ f' = f) {a b : Spec (.of Ω) ⟶ T}
  {a' b' : Spec (.of Ω) ⟶ T'} {ha : a ≫ f = y} {hb : b ≫ f = y} {ha' : a' ≫ f' = y}
  {hb' : b' ≫ f' = y} (hφa : a ≫ φ = a') (hφb : b ≫ φ = b')

/-- The **image of an arithmetic path** under a morphism `φ` over `S`: the image étale path,
whose image in `S` is the image of the original path under `f`, hence constant. -/
def map (γ : ArithmeticPath f ha hb) : ArithmeticPath f' ha' hb' where
  iso := mapFiberIso φ hφb hφa γ.iso
  mapFiberIso_iso := by rw [mapFiberIso_mapFiberIso hφ hφb hφa hb' ha' hb ha, γ.mapFiberIso_iso]

@[simp]
theorem map_iso (γ : ArithmeticPath f ha hb) :
    (map (ha' := ha') (hb' := hb') φ hφ hφa hφb γ).iso = mapFiberIso φ hφb hφa γ.iso :=
  (rfl)

/-- The image of the constant path is the constant path. -/
@[simp]
theorem map_refl : map (ha' := hb') (hb' := hb') φ hφ hφb hφb (refl f hb) = refl f' hb' :=
  ArithmeticPath.ext <| by simp

/-- The image of the inverse path is the inverse of the image. -/
@[simp]
theorem map_symm (γ : ArithmeticPath f ha hb) :
    map (ha' := hb') (hb' := ha') φ hφ hφb hφa γ.symm =
      (map (ha' := ha') (hb' := hb') φ hφ hφa hφb γ).symm :=
  ArithmeticPath.ext <| by simp

/-- The image of a composite path is the composite of the images. -/
theorem map_trans {c : Spec (.of Ω) ⟶ T} {c' : Spec (.of Ω) ⟶ T'} {hc : c ≫ f = y}
    {hc' : c' ≫ f' = y} (hφc : c ≫ φ = c') (γ : ArithmeticPath f ha hb)
    (δ : ArithmeticPath f hc ha) :
    map (ha' := hc') (hb' := hb') φ hφ hφc hφb (γ.trans δ) =
      (map (ha' := ha') (hb' := hb') φ hφ hφa hφb γ).trans
        (map (ha' := hc') (hb' := ha') φ hφ hφc hφa δ) :=
  ArithmeticPath.ext <| by
    rw [map_iso, trans_iso, trans_iso, map_iso, map_iso, mapFiberIso_trans φ _ hφa]

/-- **The image of arithmetic paths is equivariant for the geometric kernels**: precomposing
with `n ∈ N_b` and then mapping is mapping and then precomposing with the image of `n` in
`N_{b'}`. -/
theorem map_op_smul (n : geometricKernel f hb) (γ : ArithmeticPath f ha hb) :
    map (ha' := ha') (hb' := hb') φ hφ hφa hφb (op n • γ) =
      op (geometricKernelMap φ hφ hb hb' hφb n) • map φ hφ hφa hφb γ :=
  ArithmeticPath.ext <| by
    rw [map_iso, iso_op_smul, iso_op_smul, map_iso, unop_op, unop_op, mapFiberIso_trans φ _ hφb,
      coe_geometricKernelMap_apply, mapAutFiber_apply_asIso]

/-- The identity carries each arithmetic path to itself. -/
@[simp]
theorem map_id (hφ : 𝟙 T ≫ f = f) (hφa : a ≫ 𝟙 T = a) (hφb : b ≫ 𝟙 T = b)
    (γ : ArithmeticPath f ha hb) : map (ha' := ha) (hb' := hb) (𝟙 T) hφ hφa hφb γ = γ :=
  ArithmeticPath.ext <| by simp

/-- The images of arithmetic paths compose, for a morphism `χ` with a proof that it is the
composite `φ ≫ ψ`. -/
theorem map_map {ψ : T' ⟶ T''} (hψ : ψ ≫ f'' = f') {χ : T ⟶ T''} (hχ : χ ≫ f'' = f)
    (hφψ : φ ≫ ψ = χ) {a'' b'' : Spec (.of Ω) ⟶ T''} {ha'' : a'' ≫ f'' = y}
    {hb'' : b'' ≫ f'' = y} (hψa : a' ≫ ψ = a'') (hψb : b' ≫ ψ = b'') (hχa : a ≫ χ = a'')
    (hχb : b ≫ χ = b'') (γ : ArithmeticPath f ha hb) :
    map (ha' := ha'') (hb' := hb'') ψ hψ hψa hψb
        (map (ha' := ha') (hb' := hb') φ hφ hφa hφb γ) =
      map χ hχ hχa hχb γ :=
  ArithmeticPath.ext <| by rw [map_iso, map_iso, map_iso, mapFiberIso_mapFiberIso hφψ]

/-- The image of arithmetic paths is continuous. -/
@[fun_prop]
theorem continuous_map :
    Continuous (map (ha := ha) (hb := hb) (ha' := ha') (hb' := hb') φ hφ hφa hφb) := by
  refine continuous_iff_continuousAt.2 fun γ ↦ ?_
  have : Nonempty (ArithmeticPath f ha hb) := ⟨γ⟩
  -- Near `γ`, the image of `δ = (δ /ₛ γ) • γ` is `φ_* (δ /ₛ γ) • φ_* γ`.
  have h : map (ha' := ha') (hb' := hb') φ hφ hφa hφb =
      fun δ ↦ op (geometricKernelMap φ hφ hb hb' hφb (δ /ₛ γ).unop) • map φ hφ hφa hφb γ := by
    funext δ
    conv_lhs => rw [← sdiv_smul δ γ, ← op_unop (δ /ₛ γ)]
    exact map_op_smul φ hφ hφa hφb _ γ
  rw [h]
  exact ((continuous_op.comp ((geometricKernelMap φ hφ hb hb' hφb).continuous.comp
    (continuous_unop.comp (continuous_id.sdiv continuous_const)))).smul
      continuous_const).continuousAt

end Map

end ArithmeticPath

namespace Endpoint

variable (φ : T ⟶ T') (hφ : φ ≫ f' = f) (b : Endpoint f y)

/-- The **image of an endpoint** under a morphism `φ` over `S`: the point `b ≫ φ`, with the
section `σ ↦ φ_* (s_b σ)` of `π₁(T', b ≫ φ) → π₁(S, y)`. -/
def map : Endpoint f' y where
  pt := b.pt ≫ φ
  comp_eq := by rw [Category.assoc, hφ, b.comp_eq]
  sect := (mapAutFiber φ rfl).comp b.sect
  mapAutFiber_sect σ := by
    rw [ContinuousMonoidHom.comp_toFun, mapAutFiber_mapAutFiber hφ rfl _ b.comp_eq,
      b.mapAutFiber_sect]

/-- The point of the image endpoint is the image of the point. -/
theorem map_pt : (b.map φ hφ).pt = b.pt ≫ φ :=
  (rfl)

/-- The section of the image endpoint is the image of the section. -/
@[simp]
theorem map_sect_apply (σ : Aut (fiber y)) :
    (b.map φ hφ).sect σ = mapAutFiber φ (b.map_pt φ hφ).symm (b.sect σ) :=
  (rfl)

/-- The identity carries each endpoint to itself. -/
@[simp]
theorem map_id (hφ : 𝟙 T ≫ f = f) : b.map (𝟙 T) hφ = b :=
  Endpoint.ext (Category.comp_id _) fun σ ↦ by
    rw [map_sect_apply, mapAutFiber_mapAutFiber (Category.comp_id _) _ _ (Category.comp_id _),
      mapAutFiber_id, ContinuousMonoidHom.coe_id, id_eq]

/-- The images of endpoints compose, for a morphism `χ` with a proof that it is the composite
`φ ≫ ψ`. -/
theorem map_map {ψ : T' ⟶ T''} (hψ : ψ ≫ f'' = f') {χ : T ⟶ T''} (hχ : χ ≫ f'' = f)
    (hφψ : φ ≫ ψ = χ) : (b.map φ hφ).map ψ hψ = b.map χ hχ :=
  have h : b.pt ≫ χ = ((b.map φ hφ).map ψ hψ).pt := by rw [map_pt, map_pt, Category.assoc, hφψ]
  Endpoint.ext h.symm fun σ ↦ by
    rw [map_sect_apply, map_sect_apply, map_sect_apply, mapAutFiber_mapAutFiber hφψ _ _ h,
      mapAutFiber_mapAutFiber (Category.comp_id χ)]

/-- The image of the endpoint of a section `s` of `f` has the section of fundamental groups
given by the section `s ≫ φ` of `f'`, as the endpoint of `s ≫ φ` does. -/
theorem map_ofSection_sect_apply {s : S ⟶ T} (hs : s ≫ f = 𝟙 S) (σ : Aut (fiber y)) :
    ((ofSection hs y).map φ hφ).sect σ =
      mapAutFiber (s ≫ φ) (by rw [map_pt, ofSection_pt, Category.assoc]) σ := by
  rw [map_sect_apply]
  -- The point of `ofSection hs y` is `y ≫ s` by definition only, so the value of its section is
  -- substituted by `congrArg`, not by `rw`.
  exact (congrArg (mapAutFiber φ _) (ofSection_sect_apply hs y σ)).trans
    (mapAutFiber_mapAutFiber rfl rfl _ _ σ)

attribute [local instance] geometricKernelAction

/-- **The homomorphism of geometric kernels is equivariant** for the actions of `π₁(S, y)` by
conjugation through `s_b` and through the image section. -/
theorem geometricKernelMap_smul (σ : Aut (fiber y)) (n : geometricKernel f b.comp_eq) :
    geometricKernelMap φ hφ b.comp_eq (b.map φ hφ).comp_eq (b.map_pt φ hφ).symm (σ • n) =
      σ • geometricKernelMap φ hφ b.comp_eq (b.map φ hφ).comp_eq (b.map_pt φ hφ).symm n :=
  Subtype.ext <| by
    simp only [coe_geometricKernelMap_apply, coe_smul_geometricKernel, map_sect_apply, map_mul,
      map_inv]

end Endpoint

namespace ArithmeticPath

variable (φ : T ⟶ T') (hφ : φ ≫ f' = f) {a b : Endpoint f y}

attribute [local instance] Endpoint.geometricKernelAction endpointAction

/-- **The image of arithmetic paths is equivariant for `π₁(S, y)`**, acting on arithmetic paths
between `b` and `a` through `s_a` and `s_b`, and on those between their images through the image
sections. -/
theorem map_smul (σ : Aut (fiber y)) (γ : ArithmeticPath f a.comp_eq b.comp_eq) :
    map (ha' := (a.map φ hφ).comp_eq) (hb' := (b.map φ hφ).comp_eq) φ hφ
        (a.map_pt φ hφ).symm (b.map_pt φ hφ).symm (σ • γ) =
      σ • map φ hφ (a.map_pt φ hφ).symm (b.map_pt φ hφ).symm γ :=
  ArithmeticPath.ext <| by
    rw [map_iso, iso_smul, iso_smul, map_iso, mapFiberIso_trans φ _ (b.map_pt φ hφ).symm,
      mapFiberIso_trans φ _ (a.map_pt φ hφ).symm, ← mapAutFiber_apply_asIso,
      ← mapAutFiber_apply_asIso, map_inv, Endpoint.map_sect_apply, Endpoint.map_sect_apply]

/-- **Transport along the image of an arithmetic path is the image of transport**:
`t_{φ_* γ}(σ) = φ_* (t_γ(σ))`. -/
theorem transport_map (γ : ArithmeticPath f a.comp_eq b.comp_eq) (σ : Aut (fiber y)) :
    (map (ha' := (a.map φ hφ).comp_eq) (hb' := (b.map φ hφ).comp_eq) φ hφ
        (a.map_pt φ hφ).symm (b.map_pt φ hφ).symm γ).transport σ =
      mapAutFiber φ (b.map_pt φ hφ).symm (γ.transport σ) := by
  rw [transport_apply, transport_apply, map_iso, Endpoint.map_sect_apply,
    mapAutFiber_conjAut φ (a.map_pt φ hφ).symm (b.map_pt φ hφ).symm, mapFiberIso_symm]

/-- **The cocycle of the image path is the image of the cocycle of the path** under the
homomorphism of geometric kernels. -/
theorem map_ofPoint [Nonempty (ArithmeticPath f a.comp_eq b.comp_eq)]
    [Nonempty (ArithmeticPath f' (a.map φ hφ).comp_eq (b.map φ hφ).comp_eq)]
    (γ : ArithmeticPath f a.comp_eq b.comp_eq) :
    (NonabelianH1.Cocycle.ofPoint (Aut (fiber y)) γ).map (ContinuousMonoidHom.id _)
        (geometricKernelMap φ hφ b.comp_eq (b.map φ hφ).comp_eq (b.map_pt φ hφ).symm)
        (b.geometricKernelMap_smul φ hφ) =
      NonabelianH1.Cocycle.ofPoint (Aut (fiber y))
        (map (ha' := (a.map φ hφ).comp_eq) (hb' := (b.map φ hφ).comp_eq) φ hφ
          (a.map_pt φ hφ).symm (b.map_pt φ hφ).symm γ) :=
  NonabelianH1.Cocycle.map_ofPoint _ _ _ (fun n δ ↦ map_op_smul φ hφ _ _ n δ)
    (map_smul φ hφ) γ

/-- **Naturality of the path class.** Under the map
`H¹(π₁(S, y), N_b) → H¹(π₁(S, y), N_{b'})` induced by `φ`, the class of the torsor of arithmetic
paths from `b` to `a` goes to the class of the torsor of arithmetic paths from `φ_* b` to
`φ_* a`. -/
theorem map_ofTorsor [Nonempty (ArithmeticPath f a.comp_eq b.comp_eq)]
    [Nonempty (ArithmeticPath f' (a.map φ hφ).comp_eq (b.map φ hφ).comp_eq)] :
    NonabelianH1.map (ContinuousMonoidHom.id _)
        (geometricKernelMap φ hφ b.comp_eq (b.map φ hφ).comp_eq (b.map_pt φ hφ).symm)
        (b.geometricKernelMap_smul φ hφ)
        (NonabelianH1.ofTorsor (Aut (fiber y)) (ArithmeticPath f a.comp_eq b.comp_eq)) =
      NonabelianH1.ofTorsor (Aut (fiber y))
        (ArithmeticPath f' (a.map φ hφ).comp_eq (b.map φ hφ).comp_eq) :=
  NonabelianH1.map_ofTorsor _ _ _ (fun n δ ↦ map_op_smul φ hφ _ _ n δ) (map_smul φ hφ)

end ArithmeticPath

end TauCeti.FiniteEtaleScheme
