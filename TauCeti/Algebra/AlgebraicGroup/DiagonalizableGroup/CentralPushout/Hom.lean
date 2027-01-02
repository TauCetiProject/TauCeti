/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.CentralPushout.Basic
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.ComoduleAlgebra
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.Regular
import TauCeti.Algebra.Bialgebra.Hom.Basic
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Augmentation
import TauCeti.Algebra.MonoidAlgebra.MapDomain

/-!
# Homomorphisms into and out of `(G × D(Y)) / D(X)`

Let `D(X) → G = Spec H` be a central homomorphism with coordinate map `ε`, let `p : Y → X` be a
surjective homomorphism of commutative groups, and let `(G × D(Y)) / D(X)` be the affine group with
coordinate ring `TauCeti.DiagonalizableGroup.centralPushout`. This file constructs

* the homomorphism `G → (G × D(Y)) / D(X)`, which is a closed immersion, and the homomorphism
  `D(Y) → (G × D(Y)) / D(X)`; they agree on `D(X)`;
* for every homomorphism `j : Z → Y` with `p ∘ j = 1`, the homomorphism
  `(G × D(Y)) / D(X) → D(Z)` that is trivial on `G` and is `D(j)` on `D(Y)`;
* the homomorphism `(G' × D(Y)) / D(X) → (G × D(Y)) / D(X)` given by a homomorphism `G' → G` under
  `D(X)`, and the action of a group on `(G × D(Y)) / D(X)` given by an action on `G` that fixes
  `D(X)`.

For `D(X) = μ₂` and `D(Y) = 𝔾ₘ` and `j` the multiplication by `2` on `ℤ`, the second homomorphism is
`(G × 𝔾ₘ) / μ₂ → 𝔾ₘ`, `(g, z) ↦ z²`.

## Main definitions

* `TauCeti.DiagonalizableGroup.CentralPushout.inl`: the coordinate map of the homomorphism from `G`.
* `TauCeti.DiagonalizableGroup.CentralPushout.inr`: the coordinate map of the homomorphism from
  `D(Y)`.
* `TauCeti.DiagonalizableGroup.CentralPushout.toDiagonalizable`: the coordinate map of the
  homomorphism to `D(Z)`.
* `TauCeti.DiagonalizableGroup.CentralPushout.map`: functoriality in `G`.
* `TauCeti.DiagonalizableGroup.CentralPushout.mapAut`: the action induced by an action on `G` that
  fixes `D(X)`.

## Main results

* `TauCeti.DiagonalizableGroup.CentralPushout.inl_surjective`: `G` is a closed subgroup of
  `(G × D(Y)) / D(X)`.
* `TauCeti.DiagonalizableGroup.CentralPushout.mapDomainBialgHom_comp_inr`: the homomorphisms from
  `G` and `D(Y)` agree on `D(X)`.
* `TauCeti.DiagonalizableGroup.CentralPushout.comp_ι_apply_mem_range_mapDomainBialgHom`: for a
  homomorphism `D(W) → G × D(Y)` under `D(X)`, the composite with the projection pulls functions
  back into the image of `R[V]`, if the image of `V → W` contains the characters trivial on `D(X)`.

## References

* K. Buzzard, T. Gee, *The conjectural connections between automorphic representations and Galois
  representations*, §5.3.
-/

public section

open CategoryTheory TensorProduct WithConv
open TauCeti.Bialgebra.TensorProduct

namespace TauCeti.DiagonalizableGroup.CentralPushout

universe u v w x

variable {R : Type u} {Y : Type w} {X : Type x} [CommRing R] [CommGroup X] [CommGroup Y]
  {p : Y →* X}

section Homs

variable {H : Type v} [CommRing H] [HopfAlgebra R H] [Module.Flat R H]
  {ε : H →ₐc[R] MonoidAlgebra R X}
  (hε : HopfAlgebra.IsCentralPoint (toConv ε.toAlgHom)) (hp : Function.Surjective p)

/-! ### The homomorphism from `G` -/

/-- The coordinate map of the homomorphism `G → (G × D(Y)) / D(X)`. -/
noncomputable def inl : centralPushout hε hp →ₐc[R] H :=
  projectLeft.comp (ι hε hp)

theorem inl_def : inl hε hp = projectLeft.comp (ι hε hp) :=
  (rfl)

/-- The restriction of the function `h ⊗ y` to `G` is `h`. -/
@[simp]
theorem inl_ofWeight (y : Y) (h : weightSpace H ε.toCoalgHom (p y)) :
    inl hε hp (ofWeight hε hp y h) = h := by
  simp [inl]

/-- The homomorphism `G → (G × D(Y)) / D(X)` is a closed immersion. -/
theorem inl_surjective : Function.Surjective (inl hε hp) := by
  classical
  suffices LinearMap.range (inl hε hp : centralPushout hε hp →ₗ[R] H) = ⊤ from
    LinearMap.range_eq_top.mp this
  rw [eq_top_iff, ← (isInternal_weightSpace H ε.toCoalgHom).submodule_iSup_eq_top, iSup_le_iff]
  intro x h hh
  obtain ⟨y, rfl⟩ := hp x
  exact ⟨ofWeight hε hp y ⟨h, hh⟩, inl_ofWeight ..⟩

/-! ### The homomorphism from `D(Y)` -/

/-- The coordinate map of the homomorphism `D(Y) → (G × D(Y)) / D(X)`. -/
noncomputable def inr : centralPushout hε hp →ₐc[R] MonoidAlgebra R Y :=
  projectRight.comp (ι hε hp)

theorem inr_def : inr hε hp = projectRight.comp (ι hε hp) :=
  (rfl)

/-- The restriction of the function `h ⊗ y` to `D(Y)` is `h(1) • y`. -/
@[simp]
theorem inr_ofWeight (y : Y) (h : weightSpace H ε.toCoalgHom (p y)) :
    inr hε hp (ofWeight hε hp y h) =
      MonoidAlgebra.single y (Coalgebra.counit (R := R) (h : H)) := by
  simp [inr]

/-- Two morphisms out of the coordinate ring of `(G × D(Y)) / D(X)` are equal if they agree on the
functions `h ⊗ y`. -/
theorem bialgHom_ext {B : Type*} [Semiring B] [Bialgebra R B] {f g : centralPushout hε hp →ₐc[R] B}
    (hfg : ∀ y h, f (ofWeight hε hp y h) = g (ofWeight hε hp y h)) : f = g := by
  have h : (f : centralPushout hε hp →ₗ[R] B) = g :=
    linearMap_ext hε hp fun y h ↦ by simpa using hfg y h
  exact BialgHom.ext fun q ↦ by simpa using LinearMap.congr_fun h q

/-- The homomorphisms from `G` and from `D(Y)` to `(G × D(Y)) / D(X)` agree on `D(X)`. -/
theorem mapDomainBialgHom_comp_inr :
    (MonoidAlgebra.mapDomainBialgHom R p).comp (inr hε hp) = ε.comp (inl hε hp) :=
  bialgHom_ext hε hp fun y h ↦ by
    simpa using (map_eq_counit_smul_single_of_mem_weightSpace ε.toCoalgHom h.property).symm

/-! ### Homomorphisms from diagonalizable groups -/

/-- Let `D(W) → G × D(Y)` be a homomorphism under `D(X)`, where `D(X) → D(W)` is given by
`r : W → X`, and let `f` be its coordinate map. If the image of `l : V → W` contains the kernel of
`r`, then the composite `D(W) → (G × D(Y)) / D(X)` pulls functions back into the image of
`R[V] → R[W]`. So it factors through the quotient `D(V)` of `D(W)` if `l` is injective. -/
theorem comp_ι_apply_mem_range_mapDomainBialgHom {W V : Type*} [CommGroup W] [CommGroup V]
    {f : H ⊗[R] MonoidAlgebra R Y →ₐc[R] MonoidAlgebra R W} {r : W →* X}
    (hf : (MonoidAlgebra.mapDomainBialgHom R r).comp f = antidiagonal ε p) {l : V →* W}
    (hl : r.ker ≤ l.range) (q : centralPushout hε hp) :
    f.comp (ι hε hp) q ∈
      (MonoidAlgebra.mapDomainBialgHom R l : MonoidAlgebra R V →ₐ[R] MonoidAlgebra R W).range := by
  have hq : f (ι hε hp q) ∈ weightSpace (MonoidAlgebra R W)
      (MonoidAlgebra.mapDomainBialgHom R r).toCoalgHom 1 :=
    coalgHom_apply_mem_weightSpace f.toCoalgHom (by rw [← BialgHom.comp_toCoalgHom, hf])
      ((mem_range_ι_iff hε hp).mp ⟨q, rfl⟩)
  rw [weightSpace_mapDomainBialgHom, MonoidAlgebra.mem_supported] at hq
  obtain ⟨a, ha⟩ := (MonoidAlgebra.mem_range_mapDomain_iff (f := l) _).mpr fun w hw ↦ hl (hq hw)
  exact ⟨a, (congrFun (MonoidAlgebra.coe_mapDomainBialgHom R l) a).trans ha⟩

/-! ### Restriction of homomorphisms out of the quotient -/

section Lift

variable {B : Type*} [Semiring B] [Bialgebra R B] (f : B →ₐc[R] H ⊗[R] MonoidAlgebra R Y)
  (hf : (antidiagonal ε p).comp f =
    (Bialgebra.unitBialgHom R (MonoidAlgebra R X)).comp (Bialgebra.counitBialgHom R B))

/-- The homomorphism out of `(G × D(Y)) / D(X)` given by a homomorphism out of `G × D(Y)` has the
same restriction to `G`. -/
@[simp]
theorem inl_comp_lift : (inl hε hp).comp (lift hε hp f hf) = projectLeft.comp f := by
  rw [inl_def, BialgHom.comp_assoc, ι_comp_lift]

/-- The homomorphism out of `(G × D(Y)) / D(X)` given by a homomorphism out of `G × D(Y)` has the
same restriction to `D(Y)`. -/
@[simp]
theorem inr_comp_lift : (inr hε hp).comp (lift hε hp f hf) = projectRight.comp f := by
  rw [inr_def, BialgHom.comp_assoc, ι_comp_lift]

end Lift

/-! ### The homomorphism to `D(Z)` -/

section ToDiagonalizable

variable {Z : Type*} [Monoid Z] {j : Z →* Y} (hj : p.comp j = 1)

/-- The coordinate map of the homomorphism `(G × D(Y)) / D(X) → D(Z)` given by `j : Z → Y` with
`p ∘ j = 1`. It sends the class of `(g, t)` to the image of `t` under `D(j) : D(Y) → D(Z)`. -/
noncomputable def toDiagonalizable : MonoidAlgebra R Z →ₐc[R] centralPushout hε hp :=
  lift hε hp (includeRight.comp (MonoidAlgebra.mapDomainBialgHom R j)) <| by
    rw [← BialgHom.comp_assoc, antidiagonal_comp_includeRight,
      ← MonoidAlgebra.mapDomainBialgHom_comp, MonoidHom.inv_comp, hj, inv_one]
    ext; simp

@[simp]
theorem ι_toDiagonalizable (a : MonoidAlgebra R Z) :
    ι hε hp (toDiagonalizable hε hp hj a) = 1 ⊗ₜ MonoidAlgebra.mapDomainBialgHom R j a := by
  simp [toDiagonalizable]

-- The functions `h ⊗ y` are the simp normal form: products of them combine by
-- `ofWeight_mul_ofWeight`, and `ι_ofWeight` turns them into tensors, where simp can rewrite `j z`.
/-- The pullback of the character `z` of `D(Z)` is the function `1 ⊗ j z`. -/
@[simp]
theorem toDiagonalizable_single (z : Z) :
    toDiagonalizable hε hp hj (MonoidAlgebra.single z 1) =
      ofWeight hε hp (j z) ⟨1, by
        rw [← MonoidHom.comp_apply, hj]
        exact one_mem_weightSpace ε⟩ :=
  ι_injective hε hp <| by simp

/-- The homomorphism to `D(Z)` is trivial on `G`. -/
@[simp]
theorem inl_comp_toDiagonalizable : (inl hε hp).comp (toDiagonalizable hε hp hj) =
    (Bialgebra.unitBialgHom R H).comp (Bialgebra.counitBialgHom R (MonoidAlgebra R Z)) := by
  rw [toDiagonalizable, inl_comp_lift, ← BialgHom.comp_assoc, projectLeft_comp_includeRight,
    BialgHom.unitBialgHom_comp_counitBialgHom_comp]

/-- The homomorphism to `D(Z)` is `D(j)` on `D(Y)`. -/
@[simp]
theorem inr_comp_toDiagonalizable :
    (inr hε hp).comp (toDiagonalizable hε hp hj) = MonoidAlgebra.mapDomainBialgHom R j := by
  rw [toDiagonalizable, inr_comp_lift, ← BialgHom.comp_assoc, projectRight_comp_includeRight,
    BialgHom.id_comp]

end ToDiagonalizable

end Homs

/-! ### Functoriality in `G` -/

section Map

variable {H H' H'' : Type*} [CommRing H] [HopfAlgebra R H] [Module.Flat R H]
  [CommRing H'] [HopfAlgebra R H'] [Module.Flat R H']
  [CommRing H''] [HopfAlgebra R H''] [Module.Flat R H'']
  {ε : H →ₐc[R] MonoidAlgebra R X} {ε' : H' →ₐc[R] MonoidAlgebra R X}
  {ε'' : H'' →ₐc[R] MonoidAlgebra R X}
  (hε : HopfAlgebra.IsCentralPoint (toConv ε.toAlgHom))
  (hε' : HopfAlgebra.IsCentralPoint (toConv ε'.toAlgHom))
  (hε'' : HopfAlgebra.IsCentralPoint (toConv ε''.toAlgHom))
  (hp : Function.Surjective p)

/-- The coordinate map of the homomorphism `(G' × D(Y)) / D(X) → (G × D(Y)) / D(X)` given by a
homomorphism `G' → G` under `D(X)` with coordinate map `f`. -/
noncomputable def map (f : H →ₐc[R] H') (hf : ε'.comp f = ε) :
    centralPushout hε hp →ₐc[R] centralPushout hε' hp :=
  lift hε' hp ((Bialgebra.TensorProduct.map f (.id R (MonoidAlgebra R Y))).comp (ι hε hp)) <| by
    rw [← BialgHom.comp_assoc, antidiagonal_comp_map hf, antidiagonal_comp_ι]

@[simp]
theorem ι_map (f : H →ₐc[R] H') (hf : ε'.comp f = ε) (q : centralPushout hε hp) :
    ι hε' hp (map hε hε' hp f hf q) =
      Bialgebra.TensorProduct.map f (.id R (MonoidAlgebra R Y)) (ι hε hp q) := by
  simp [map]

@[simp]
theorem map_ofWeight (f : H →ₐc[R] H') (hf : ε'.comp f = ε) (y : Y)
    (h : weightSpace H ε.toCoalgHom (p y)) :
    map hε hε' hp f hf (ofWeight hε hp y h) =
      ofWeight hε' hp y ⟨f h,
        coalgHom_apply_mem_weightSpace f.toCoalgHom (by rw [← BialgHom.comp_toCoalgHom, hf])
          h.property⟩ :=
  ι_injective hε' hp <| by simp [map]

@[simp]
theorem map_id : map hε hε hp (.id R H) (BialgHom.comp_id ε) = .id R _ :=
  bialgHom_ext hε hp fun y h ↦ by simp

theorem map_comp_map (f : H →ₐc[R] H') (hf : ε'.comp f = ε) (g : H' →ₐc[R] H'')
    (hg : ε''.comp g = ε') :
    (map hε' hε'' hp g hg).comp (map hε hε' hp f hf) =
      map hε hε'' hp (g.comp f) (by rw [← BialgHom.comp_assoc, hg, hf]) :=
  bialgHom_ext hε hp fun y h ↦ by simp

/-- The homomorphism to `D(Z)` is natural in `G`. -/
@[simp]
theorem map_comp_toDiagonalizable {Z : Type*} [Monoid Z] {j : Z →* Y} (hj : p.comp j = 1)
    (f : H →ₐc[R] H') (hf : ε'.comp f = ε) :
    (map hε hε' hp f hf).comp (toDiagonalizable hε hp hj) = toDiagonalizable hε' hp hj :=
  BialgHom.ext fun a ↦ ι_injective hε' hp <| by simp

/-- The homomorphism from `G` is natural in `G`. -/
@[simp]
theorem inl_comp_map (f : H →ₐc[R] H') (hf : ε'.comp f = ε) :
    (inl hε' hp).comp (map hε hε' hp f hf) = f.comp (inl hε hp) :=
  bialgHom_ext hε hp fun y h ↦ by simp

/-- The homomorphism from `D(Y)` is natural in `G`. -/
@[simp]
theorem inr_comp_map (f : H →ₐc[R] H') (hf : ε'.comp f = ε) :
    (inr hε' hp).comp (map hε hε' hp f hf) = inr hε hp :=
  bialgHom_ext hε hp fun y h ↦ by simp

end Map

section MapAut

variable {H : CommHopfAlgCat.{v} R} [Module.Flat R H] {ε : H →ₐc[R] MonoidAlgebra R X}
  (hε : HopfAlgebra.IsCentralPoint (toConv ε.toAlgHom)) (hp : Function.Surjective p)
  {W : Type*} [Group W] (σ : W →* Aut H) (hσ : ∀ w, ε.comp (σ w).asIso.hom.hom = ε)

/-- Two automorphisms of the coordinate ring of `(G × D(Y)) / D(X)` are equal if they agree on the
functions `h ⊗ y`. -/
private theorem aut_ext {a b : Aut (centralPushout hε hp)}
    (hab : ∀ y h, a.asIso.hom.hom (ofWeight hε hp y h) = b.asIso.hom.hom (ofWeight hε hp y h)) :
    a = b :=
  Aut.ext <| Iso.ext <| CommHopfAlgCat.hom_ext <| bialgHom_ext hε hp hab

/-- The action of a group `W` on the coordinate ring of `(G × D(Y)) / D(X)` given by an action `σ`
on the coordinate ring of `G` that fixes the homomorphism `D(X) → G`. -/
noncomputable def mapAut : W →* Aut (centralPushout hε hp) where
  toFun w := .of
    { hom := CommHopfAlgCat.ofHom (map hε hε hp (σ w).asIso.hom.hom (hσ w))
      inv := CommHopfAlgCat.ofHom (map hε hε hp (σ w⁻¹).asIso.hom.hom (hσ w⁻¹))
      hom_inv_id := by
        ext1
        exact bialgHom_ext hε hp fun y h ↦ by simp
      inv_hom_id := by
        ext1
        exact bialgHom_ext hε hp fun y h ↦ by simp }
  map_one' := aut_ext hε hp fun y h ↦ by simp
  map_mul' s t := aut_ext hε hp fun y h ↦ by simp

@[simp]
theorem mapAut_apply_asIso_hom_hom (w : W) :
    (mapAut hε hp σ hσ w).asIso.hom.hom = map hε hε hp (σ w).asIso.hom.hom (hσ w) :=
  (rfl)

/-- An element that acts trivially on `G` acts trivially on `(G × D(Y)) / D(X)`. -/
theorem ker_le_ker_mapAut : σ.ker ≤ (mapAut hε hp σ hσ).ker := fun w hw ↦ by
  rw [MonoidHom.mem_ker] at hw ⊢
  exact aut_ext hε hp fun y h ↦ by simp [hw]

end MapAut

end TauCeti.DiagonalizableGroup.CentralPushout
