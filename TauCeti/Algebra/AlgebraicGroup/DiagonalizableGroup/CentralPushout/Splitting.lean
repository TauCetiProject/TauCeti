/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.CentralPushout.Points
import TauCeti.Algebra.Bialgebra.Hom.CodRestrictOfInjective
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Augmentation

/-!
# Splittings of `(G × D(Y)) / D(X) → D(Z)`

Let `D(X) → G = Spec H` be a central homomorphism with coordinate map `ε`, and let
`1 → Z → Y → X → 1` be an exact sequence of commutative groups, with maps `j` and `p`. Then
`(G × D(Y)) / D(X)`, where `D(X)` is embedded by `t ↦ (t, t⁻¹)`, is an extension of `D(Z)` by `G`.
Suppose that the inverse of `D(X) → G` extends to a homomorphism `f : D(Y) → G`. Then
`t ↦ (f t, t)` is a homomorphism `D(Y) → G × D(Y)` that sends `D(X)` into the subgroup by which we
divide. So it induces a homomorphism
```text
D(Z) = D(Y) / D(X) → (G × D(Y)) / D(X),
```
which splits the extension. This file constructs it on coordinate rings, over every base ring. It
is central if `f` is central, and it is fixed by the automorphisms of `G` that fix `f`.

For `D(X) = μ₂` and `D(Y) = 𝔾ₘ` with `j` the multiplication by `2` on `ℤ`, the extension is
`(G × 𝔾ₘ) / μ₂ → 𝔾ₘ`, `[(g, z)] ↦ z²`. The homomorphism `f` is a cocharacter of `G` that extends
`μ₂ → G`, and the splitting sends `z²` to `[(f z, z)]`.

## Main definitions

* `TauCeti.DiagonalizableGroup.CentralPushout.splitting`: the coordinate map of the homomorphism
  from `D(Z)`.

## Main results

* `TauCeti.DiagonalizableGroup.CentralPushout.splitting_comp_toDiagonalizable`: it is a section of
  the homomorphism to `D(Z)`.
* `TauCeti.DiagonalizableGroup.CentralPushout.mapDomain_splitting_comp`: its value at the image of
  `t ∈ D(Y)` is the class of `(f t, t)`.
* `TauCeti.DiagonalizableGroup.CentralPushout.splitting_comp_map`: it is natural in `G`.
* `TauCeti.DiagonalizableGroup.CentralPushout.isCentralPoint_splitting`: it is central if `f` is.

## References

* K. Buzzard, T. Gee, *The conjectural connections between automorphic representations and Galois
  representations*, §5.3, for the quotient `(G × 𝔾ₘ) / μ₂`.
-/

public section

open CategoryTheory TensorProduct WithConv
open TauCeti.Bialgebra.TensorProduct

namespace TauCeti.DiagonalizableGroup.CentralPushout

variable {R Y X Z : Type*} [CommRing R] [CommGroup X] [CommGroup Y] [CommGroup Z]
  {p : Y →* X} {j : Z →* Y}

section Graph

variable {H : Type*} [CommRing H] [HopfAlgebra R H] (f : H →ₐc[R] MonoidAlgebra R Y)

/-- The coordinate map of the homomorphism `D(Y) → G × D(Y)`, `t ↦ (f t, t)`. It is the homomorphism
`t ↦ (f t, (t⁻¹)⁻¹)`. -/
private noncomputable abbrev graph : H ⊗[R] MonoidAlgebra R Y →ₐc[R] MonoidAlgebra R Y :=
  antidiagonal f (MonoidHom.id Y)⁻¹

private theorem graph_tmul (h : H) (a : MonoidAlgebra R Y) : graph f (h ⊗ₜ a) = f h * a := by
  simp

private theorem mapDomainBialgHom_comp_graph {ε : H →ₐc[R] MonoidAlgebra R X}
    (hf : (MonoidAlgebra.mapDomainBialgHom R p⁻¹).comp f = ε) :
    (MonoidAlgebra.mapDomainBialgHom R p⁻¹).comp (graph f) = antidiagonal ε p := by
  subst hf
  exact BialgHom.coe_toAlgHom_injective <| Algebra.TensorProduct.ext' fun h a ↦ by simp

end Graph

section Splitting

variable {H : Type*} [CommRing H] [HopfAlgebra R H] [Module.Flat R H]
  {ε : H →ₐc[R] MonoidAlgebra R X} (hε : HopfAlgebra.IsCentralPoint (toConv ε.toAlgHom))
  (hp : Function.Surjective p) (hj : Function.Injective j) (hjp : p.ker ≤ j.range)
  (f : H →ₐc[R] MonoidAlgebra R Y) (hf : (MonoidAlgebra.mapDomainBialgHom R p⁻¹).comp f = ε)

include hj hjp hf in
private theorem graph_ι_mem_range (q : centralPushout hε hp) :
    (graph f).comp (ι hε hp) q ∈
      (MonoidAlgebra.mapDomainBialgHom R j : MonoidAlgebra R Z →ₐ[R] MonoidAlgebra R Y).range := by
  have hq : graph f (ι hε hp q) ∈ weightSpace (MonoidAlgebra R Y)
      (MonoidAlgebra.mapDomainBialgHom R p⁻¹).toCoalgHom 1 :=
    coalgHom_apply_mem_weightSpace (graph f).toCoalgHom
      (by rw [← BialgHom.comp_toCoalgHom, mapDomainBialgHom_comp_graph f hf])
      ((mem_range_ι_iff hε hp).mp ⟨q, rfl⟩)
  rw [weightSpace_mapDomainBialgHom, MonoidAlgebra.mem_supported] at hq
  refine AlgHom.mem_range _ |>.mpr ⟨MonoidAlgebra.comapDomain j hj (graph f (ι hε hp q)), ?_⟩
  rw [BialgHom.coe_toAlgHom, MonoidAlgebra.coe_mapDomainBialgHom, BialgHom.comp_apply]
  exact MonoidAlgebra.mapDomain_comapDomain (hq.trans fun y hy ↦ hjp (by simpa using hy)) hj

/-- **The splitting given by an extension of the inverse of `D(X) → G` to `D(Y)`.** If
`f : D(Y) → G` restricts to the inverse of `D(X) → G`, this is the coordinate map of the
homomorphism `D(Z) → (G × D(Y)) / D(X)` that sends the image of `t ∈ D(Y)` to the class of
`(f t, t)`. -/
noncomputable def splitting : centralPushout hε hp →ₐc[R] MonoidAlgebra R Z :=
  ((graph f).comp (ι hε hp)).codRestrictOfInjective (MonoidAlgebra.mapDomainBialgHom R j)
    (MonoidAlgebra.mapDomainBialgHom_injective_of_injective R hj)
    (graph_ι_mem_range hε hp hj hjp f hf)

private theorem mapDomainBialgHom_splitting (q : centralPushout hε hp) :
    MonoidAlgebra.mapDomainBialgHom R j (splitting hε hp hj hjp f hf q) = graph f (ι hε hp q) := by
  rw [splitting, BialgHom.codRestrictOfInjective_comp_apply, BialgHom.comp_apply]

/-- The composite of `D(Y) → D(Z)` with the splitting is `t ↦ [(f t, t)]`, on the functions
`h ⊗ y`. -/
@[simp]
theorem mapDomainBialgHom_splitting_ofWeight (y : Y) (h : weightSpace H ε.toCoalgHom (p y)) :
    MonoidAlgebra.mapDomainBialgHom R j (splitting hε hp hj hjp f hf (ofWeight hε hp y h)) =
      f h * MonoidAlgebra.single y 1 := by
  rw [mapDomainBialgHom_splitting, ι_ofWeight, graph_tmul]

/-- The splitting is a section of the homomorphism to `D(Z)`. -/
@[simp]
theorem splitting_comp_toDiagonalizable (hj₁ : p.comp j = 1) :
    (splitting hε hp hj hjp f hf).comp (toDiagonalizable hε hp hj₁) = .id R _ :=
  BialgHom.ext fun a ↦ MonoidAlgebra.mapDomainBialgHom_injective_of_injective R hj <| by
    rw [BialgHom.comp_apply, mapDomainBialgHom_splitting, ι_toDiagonalizable, graph_tmul, map_one,
      one_mul, BialgHom.id_apply]

variable {A : Type*} [CommRing A] [Algebra R A]

/-- The splitting sends the image `χ ∘ j` in `D(Z)` of a point `χ` of `D(Y)` to the class of
`(f χ, χ)`. -/
theorem mapDomain_splitting_comp (χ : Y →* Aˣ) :
    BialgHom.mapDomain (splitting hε hp hj hjp f hf) (pointsMulEquiv.symm (χ.comp j)) =
      mk hε hp (BialgHom.mapDomain f (pointsMulEquiv.symm χ), χ) := by
  have hχ : (pointsMulEquiv (R := R)).symm (χ.comp j) =
      BialgHom.mapDomain (MonoidAlgebra.mapDomainBialgHom R j) (pointsMulEquiv.symm χ) := by
    rw [MulEquiv.symm_apply_eq]
    ext z
    simp
  rw [hχ, ← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp]
  exact points_ext fun y h ↦ by simp [BialgHom.mapDomain_apply]

/-- The splitting is central if the homomorphism `D(Y) → G` is central. -/
theorem isCentralPoint_splitting (hf₁ : HopfAlgebra.IsCentralPoint (toConv f.toAlgHom)) :
    HopfAlgebra.IsCentralPoint (toConv (splitting hε hp hj hjp f hf).toAlgHom) := by
  -- It suffices to consider the composite `D(Y) → (G × D(Y)) / D(X)`, which factors through the
  -- central homomorphism `t ↦ (f t, t)`.
  have hgraph : HopfAlgebra.IsCentralPoint (toConv (graph f).toAlgHom) :=
    isCentralPoint_antidiagonal hf₁
  rw [← HopfAlgebra.isCentralPoint_mapValue_iff
    (φ := (MonoidAlgebra.mapDomainBialgHom R j).toAlgHom)
    (MonoidAlgebra.mapDomainBialgHom_injective_of_injective R hj)]
  convert hgraph.mapDomain_of_injective (ι_injective hε hp)
  exact ofConv_injective <| AlgHom.ext fun q ↦ by
    simp [BialgHom.mapDomain_apply, AlgHom.mapValue_apply, mapDomainBialgHom_splitting]

end Splitting

section Map

variable {H H' : Type*} [CommRing H] [HopfAlgebra R H] [Module.Flat R H]
  [CommRing H'] [HopfAlgebra R H'] [Module.Flat R H']
  {ε : H →ₐc[R] MonoidAlgebra R X} {ε' : H' →ₐc[R] MonoidAlgebra R X}
  (hε : HopfAlgebra.IsCentralPoint (toConv ε.toAlgHom))
  (hε' : HopfAlgebra.IsCentralPoint (toConv ε'.toAlgHom))
  (hp : Function.Surjective p) (hj : Function.Injective j) (hjp : p.ker ≤ j.range)

/-- The splitting is natural in `G`. In particular, it is fixed by the automorphisms of `G` that fix
the homomorphism `D(Y) → G`. -/
@[simp]
theorem splitting_comp_map (f : H' →ₐc[R] MonoidAlgebra R Y)
    (hf : (MonoidAlgebra.mapDomainBialgHom R p⁻¹).comp f = ε') (g : H →ₐc[R] H')
    (hg : ε'.comp g = ε) :
    (splitting hε' hp hj hjp f hf).comp (map hε hε' hp g hg) =
      splitting hε hp hj hjp (f.comp g) (by rw [← BialgHom.comp_assoc, hf, hg]) :=
  bialgHom_ext hε hp fun y h ↦ MonoidAlgebra.mapDomainBialgHom_injective_of_injective R hj <| by
    simp

end Map

end TauCeti.DiagonalizableGroup.CentralPushout
